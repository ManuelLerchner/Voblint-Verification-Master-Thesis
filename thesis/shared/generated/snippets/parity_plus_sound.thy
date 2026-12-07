(* src/Analyses/Parity/Parity_Domain.thy *)
lemma parity_plus_sound:
  "i \<in> gamma_parity a \<Longrightarrow> j \<in> gamma_parity b \<Longrightarrow> i + j \<in> gamma_parity (a + b)"
