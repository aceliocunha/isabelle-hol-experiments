theory ex03
  imports Complex_Main

begin

definition p :: "real => real" where "p x = x + 1"
definition q :: "real => real" where "q x = x ^ 2"

lemma composicao: "(q o p) x = x ^ 2 + 2 * x + 1"
by (simp add: p_def q_def power2_eq_square algebra_simps)

lemma nao_comuta: "(q o p) 1 ~= (p o q) (1::real)"
by (simp add: p_def q_def)
end