(* Export which named facts each proof uses, read from the kernel's derivations.

   An edge X -> Y means the derivation of X refers to Y directly: unnamed
   intermediate results are followed through, named ones stop the search. *)

signature PROOF_DEPS =
sig
  val json: string list -> theory -> string
end;

structure Proof_Deps: PROOF_DEPS =
struct

fun session_of thy = Long_Name.qualifier (Context.theory_long_name thy);

fun quote_json s =
  "\"" ^ String.translate (fn #"\"" => "\\\"" | #"\\" => "\\\\" | c => String.str c) s ^ "\"";

fun json prefixes thy =
  let
    val owned = (thy :: Theory.ancestors_of thy)
      |> filter (fn t => exists (fn p => String.isPrefix p (session_of t)) prefixes)
      |> map (fn t => (Context.theory_base_name t, session_of t))
      |> Symtab.make_list |> Symtab.map (K hd);
    fun owner name = hd (Long_Name.explode name);
    val lookup = Global_Theory.lookup_thm_id thy;

    (* A named fact's derivation starts with a node for the fact itself. *)
    fun uses self th =
      let
        fun visit (i, node) (seen, names) =
          if Inttab.defined seen i then (seen, names)
          else
            let val seen' = Inttab.update (i, ()) seen in
              (case lookup (Proofterm.thm_id (i, node)) of
                SOME ((name, _), _) =>
                  if name = self then fold visit (Proofterm.thm_node_thms node) (seen', names)
                  else (seen', Symtab.update (name, ()) names)
              | NONE => fold visit (Proofterm.thm_node_thms node) (seen', names))
            end;
      in fold visit (Thm.thm_deps (Thm.transfer thy th)) (Inttab.empty, Symtab.empty) |> #2 end;

    val facts_table = Global_Theory.facts_of thy;
    val space = Facts.space_of facts_table;
    fun entry (name, thms) =
      let
        val deps = Symtab.keys (fold (fn th => curry (Symtab.merge (K true)) (uses name th)) thms Symtab.empty);
        val (mine, library) = List.partition (Symtab.defined owned o owner) deps;
        val {pos, concealed, ...} = Name_Space.the_entry space name;
        val line = the_default 0 (Position.line_of pos);
      in
        quote_json name ^ ": {\"session\": " ^ quote_json (the (Symtab.lookup owned (owner name))) ^
        ", \"line\": " ^ string_of_int line ^
        ", \"internal\": " ^ Bool.toString concealed ^
        ", \"library\": " ^ string_of_int (length library) ^
        ", \"deps\": [" ^ commas (map quote_json mine) ^ "]}"
      end;
  in
    Facts.dest_static true [] facts_table
    |> filter (Symtab.defined owned o owner o #1)
    |> Par_List.map entry
    |> space_implode ",\n"
    |> enclose "{\n" "\n}\n"
  end;

end;
