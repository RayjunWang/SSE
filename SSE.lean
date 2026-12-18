import Solutions.Sol_WilliamsSSE_direct

set_option autoImplicit false
namespace WilliamsSSE

/-- There is a total computable algorithm which returns a valid word
of elementary strong shift equivalences exactly on positive inputs. -/
theorem strongShiftEquivalence_decidable :
    ∃ solve : Code × Code → Option Word, Computable solve ∧
      ∀ p : Code × Code,
        ((solve p).isSome = true ↔ SSE (decode p.1) (decode p.2)) ∧
        ∀ w : Word, solve p = some w → ValidWord (decode p.1) (decode p.2) w :=
  _root_.solution

/-- The equivalent Boolean decision statement. -/
theorem strongShiftEquivalence_decision : Checks.Decision :=
  Checks.target_implies_decision strongShiftEquivalence_decidable

end WilliamsSSE
