theory Scratch
  imports Complex_Main

begin

definition f:: "real \<Rightarrow> real" where "f x = 3  * x"
 
lemma f_aditiva: "f (x + y) = f  x + f y"
  unfolding f_def by (simp add: algebra_simps)

lemma f_homogenea: "f (a  * x) = a * f x"
  unfolding f_def by (simp add: algebra_simps)

lemma f_superposicao: "f (a * x + b * y) = a * f x + b * f y"

  unfolding f_def by (simp add: algebra_simps)


lemma f_linear : "linear f"
  
  unfolding linear_iff f_def 
  by (simp add: algebra_simps )
thm f_linear
end


