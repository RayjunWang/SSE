import Definitions.Def_WilliamsSSE_Matrices

set_option autoImplicit false

namespace WilliamsSSE

abbrev Word := List (ℕ × List ℕ × List ℕ)

def ValidWord (A B : Square) : Word → Prop
  | [] => A = B
  | (n, xs, ys) :: rest =>
    let R := rectangle A.1 n xs
    let S := rectangle n A.1 ys
    A.2 = R * S ∧ ValidWord ⟨n, S * R⟩ B rest

end WilliamsSSE
