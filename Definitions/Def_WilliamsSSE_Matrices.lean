import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace WilliamsSSE

abbrev Square := Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ

abbrev Code := ℕ × List ℕ

def rectangle (m n : ℕ) (xs : List ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j => xs.getD (i.val * n + j.val) 0

def decode (c : Code) : Square :=
  ⟨c.1, rectangle c.1 c.1 c.2⟩

def Elementary (A B : Square) : Prop :=
  ∃ R : Matrix (Fin A.1) (Fin B.1) ℕ, ∃ S : Matrix (Fin B.1) (Fin A.1) ℕ,
    A.2 = R * S ∧ B.2 = S * R

def SSE (A B : Square) : Prop :=
  Relation.ReflTransGen Elementary A B

def ShiftEquivalent (A B : Square) : Prop :=
  ∃ l : ℕ, 0 < l ∧
    ∃ R : Matrix (Fin A.1) (Fin B.1) ℕ, ∃ S : Matrix (Fin B.1) (Fin A.1) ℕ,
      A.2 * R = R * B.2 ∧ S * A.2 = B.2 * S ∧ R * S = A.2 ^ l ∧ S * R = B.2 ^ l

end WilliamsSSE
