theory ex04
  imports "HOL-Analysis.Analysis"
begin

lemma produto_linear:
  fixes A :: "real^2^2"
  shows "linear (%x. A *v x)"
  by (rule matrix_vector_mul_linear)

lemma produto_aditivo:
  fixes A :: "real^2^2"
  shows "A *v (x + y) = A *v x + A *v y"
  by (rule linear_add [OF matrix_vector_mul_linear])

lemma produto_homogeneo:
 fixes A :: "real^2^2"
 shows "A *v (c *R x) = c *R (A *v x)"
 by (rule linear_scale [OF matrix_vector_mul_linear])

end
