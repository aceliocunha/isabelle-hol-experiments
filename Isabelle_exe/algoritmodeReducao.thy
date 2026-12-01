theory algoritmodeReducao
  imports Complex_Main
begin

definition somaZ2 :: "nat list \<Rightarrow> nat list \<Rightarrow> nat list" where
  "somaZ2 a b = filter (\<lambda>x. x \<notin> set b) a @ filter (\<lambda>x. x \<notin> set a) b"


definition low :: "nat list \<Rightarrow> nat option" where 
  "low c = (if c = [] then None else Some (foldr max c 0))"


fun reduzCol :: "nat list list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list" where
"reduzCol prev c 0 = c"
| "reduzCol prev c (Suc f) =
(case low c of
None \<Rightarrow> c
| Some l \<Rightarrow> (case find (\<lambda>p. low p = Some l) prev of
None \<Rightarrow> c
| Some p \<Rightarrow> reduzCol prev (somaZ2 c p) f))"

definition reduz :: "nat list list \<Rightarrow> nat list list" where 
  "reduz cols = foldl (\<lambda>acc c. acc @ [reduzCol acc c 100]) [] cols"

definition pares :: "nat list list \<Rightarrow> (nat \<times> nat) list" where
"pares R = List.map_filter
(\<lambda>j. case low (R ! j) of None \<Rightarrow> None | Some i \<Rightarrow> Some (i, Suc j))
[0..<length R]"

definition D :: "nat list list" where
  "D = [[], [], [], [1, 2], [2, 3], [1, 3], [4, 5, 6]]"


lemma pares_triangulo: "pares (reduz D) = [(2,4), (3, 5), (6, 7)]"
  by eval

lemma coluna6_zera: "reduz D ! 5 = []"
  by eval

end
