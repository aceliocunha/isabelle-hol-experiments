theory ex01
  imports Complex_Main
begin

definition g:: "real \<Rightarrow> real" where "g x = 2 * x + 1"

lemma g_nao_aditiva: "~ (ALL x y. g (x + y) = g x + g y)"

proof 
  assume H: "ALL x y. g (x + y) = g x + g y"
  hence "g (0 + 0) = g 0 + g 0" by blast
  thus False by (simp add: g_def)

qed


lemma g_zero: "g 0 \<noteq> 0"

  by (simp add: g_def)



end