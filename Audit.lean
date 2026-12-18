import SSE
import Lean.Util.CollectAxioms

/-! Fail CI for any unexpected axiom in the public results, transitively.
Explicit theorem arguments are visible in the printed declarations. -/
set_option autoImplicit false
open Lean WilliamsSSE
#check WilliamsSSE.strongShiftEquivalence_decidable
#check WilliamsSSE.strongShiftEquivalence_decision
#check WilliamsSSE.sse_implies_shiftEquivalent
#check Checks.decision_implies_target
#check certificate_theorem
#check recognition_theorem
#check table_theorem
#check Patterns.target
#check Periods.Plan.target
#check SG.necessary
#check SG.detect
#check SG.finite_cutoff
#check SG.equivalent
#check mixing_theorem
#check generator_theorem
#check signed_theorem
#check Linear.certificates
#check computed_lag
#check lifting_suffices
#check Bridge.prescribed
#check Bridge.interpretation
#check Bridge.matched_route
#check normalization_suffices
#check Bridge.paired
#check Bridge.Lifts.deep
#check Rotation.padded
#check Delay.vanishing
#check Detection.eliminate
#check Detection.constant
#check Detection.choose
#check preparation_suffices
#check Marker.Full.removable
#check Marker.paired
#check Marker.Pin.same
#check Perron.joint
#check Perron.Matched.coefficients
#check Perron.Law.time_window
#check Duration.Origin.action
#check Duration.Origin.monitored
#check Duration.packet
#check Duration.Packet.seeded
#check Duration.Fit.lower
#check Duration.Packet.anchors
#check Duration.Fit.double
#check Duration.Fit.clear
#check Duration.Apart.compare
#check Duration.greedy
#check Duration.Aligned.raise
#check Duration.twin
#check Duration.Twin.equip
#check Duration.Equipped.units
#check Duration.Equipped.words

run_cmd do
  if (← getEnv).contains `OpenProblems.QEDE206.Claim then
    throwError "The direct import graph unexpectedly includes the optional QED-E206 definition"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``sse_implies_shiftEquivalent, ``Checks.valid_iff_sse, ``Checks.accepts_iff,
      ``Checks.accepts_prim, ``Checks.decision_implies_target, ``Signed.target, ``Periods.flip,
      ``Periods.small_prim, ``Periods.closed,
      ``LocalTest.global, ``LocalTest.checked, ``Corners.two_corners,
      ``certificate_theorem, ``recognition_theorem, ``Tables.program, ``Characters.target, ``Patterns.target,
      ``Orbits.Iso.cost_comp, ``Periods.aligned, ``Periods.Plan.vanish, ``Periods.Plan.triangle,
      ``Streams.recurrence, ``Periods.Plan.Balanced.neutral, ``SG.triangle, ``SG.exists_cost,
      ``SG.invariant, ``SG.necessary, ``SG.detect, ``SG.finite_cutoff, ``SG.actual, ``SG.equivalent,
      ``mixing_theorem, ``SG.transport, ``Colours.recurrent, ``Arithmetic.compress,
      ``Arithmetic.bound, ``Arithmetic.lag_bound, ``Swap.reduce, ``generator_theorem,
      ``Linear.inject_profiles, ``Linear.shorten, ``Linear.lag_bound, ``Linear.limit_prim, ``signed_theorem,
      ``Lattice.Splitting.splits, ``Lattice.reduce, ``Lattice.connect, ``Lattice.equal_shape,
      ``Lattice.isomorphism, ``Lattice.generators, ``Lattice.estimates,
      ``Lattice.length_prim, ``Lattice.ratio_prim,
      ``WilliamsSSE.Order.Reduction.perfect, ``WilliamsSSE.Order.Reduction.killed,
      ``WilliamsSSE.Order.Presentation.bounded, ``WilliamsSSE.Order.Presentation.generate,
      ``WilliamsSSE.Order.Radical.lift, ``WilliamsSSE.Order.descend,
      ``Lattice.intersect_bound, ``Lattice.representative, ``WilliamsSSE.Order.sums,
      ``WilliamsSSE.Order.Input.near, ``WilliamsSSE.Order.Input.dense, ``WilliamsSSE.Order.bound_prim,
      ``Filtered.dense, ``Filtered.near, ``Linear.arithmetic, ``Linear.sizes_prim, ``Linear.certificates,
      ``computed_lag, ``lifting_suffices,
      ``Bridge.prescribed, ``Bridge.Model.rank, ``Bridge.Model.torsionFree,
      ``Bridge.matched_route, ``Bridge.core_result_board, ``normalization_suffices,
      ``Elementary.based, ``Bridge.paired, ``Bridge.lift_pair, ``Bridge.Lifts.deep,
      ``Calm.cost, ``Calm.tails, ``Calm.Jump.link, ``Delay.row_relation,
      ``Delay.col_relation, ``Delay.lower, ``Delay.upper,
      ``Delay.model, ``Delay.mono_row, ``Delay.mono_col, ``Delay.vanishing,
      ``Stack.price_sum, ``Circuit.tick, ``Circuit.read, ``Detection.price_formula,
      ``Detection.eliminate, ``Detection.cut, ``Detection.constant,
      ``Detection.recover, ``Detection.reading, ``Detection.pair_equal, ``Detection.choose,
      ``Detection.Rotations.spec, ``Bridge.Protected.ready, ``preparation_suffices,
      ``Marker.Full.removable, ``Marker.Memory.fresh, ``Marker.paired, ``Marker.Pin.same,
      ``Perron.exists_eigen, ``Perron.Both.root, ``Perron.Law.uniform,
      ``Perron.joint, ``Perron.Matched.coefficients, ``Perron.Law.time_window,
      ``Duration.traffic, ``Duration.counts, ``Duration.Counts.envelope,
      ``Duration.Monitored.bound, ``Duration.start_word,
      ``Duration.Origin.action, ``Duration.Origin.monitored, ``Duration.packet,
      ``Duration.Packet.seeded, ``Duration.Fit.lower, ``Duration.Fit.allocate,
      ``Duration.Packet.anchors, ``Duration.Fit.erase, ``Duration.Fit.double,
      ``Duration.Fit.clear, ``Duration.cycles_induced, ``Duration.cycles_expansion,
      ``Duration.Apart.compare, ``Duration.Apart.cap, ``Duration.Origin.count,
      ``Duration.greedy, ``Duration.band, ``Duration.Fit.arrange, ``Duration.Standard.extend,
      ``Duration.Aligned.double, ``Duration.Aligned.raise, ``Duration.twin,
      ``Duration.Stock.floor, ``Duration.Fit.thin, ``Duration.Twin.equip,
      ``Duration.Packet.square, ``Duration.Equipped.units, ``Duration.Equipped.words,
      ``Estimate.Traffic.profile, ``Estimate.SafeTail.prepared, ``Estimate.initial_prepared,
      ``Phase.Cut.path, ``Phase.Cut.finite, ``Estimate.Profile.reserve,
      ``Phase.Endpoint.moved, ``Phase.ambient_weights, ``Phase.live,
      ``Phase.Palette.flexible, ``Phase.high_choices, ``Phase.Context.complete,
      ``Phase.Rail.to_site, ``Phase.allowed_bill, ``Phase.Purchased.choice, ``Phase.Purchased.add,
      ``Phase.spin_paid, ``Phase.switch_paid, ``Switch.cost, ``Phase.Context.resolve,
      ``Duration.Standard.exact_points, ``Duration.Origin.available, ``Duration.Origin.above,
      ``Duration.normalize_padded, ``Duration.Parameters.realize, ``parameters_suffice,
      ``Timing.feasible, ``Timing.primitive_realization, ``strongShiftEquivalence_decidable,
      ``strongShiftEquivalence_decision,
      ``Detection.Linked.paid, ``Detection.choose_linked, ``Phase.correction,
      ``Joint.multiply, ``Rotation.value, ``Rotation.padded,
      ``Bridge.Model.lag, ``Bridge.price_add, ``Bridge.interpretation,
      ``Periods.Plan.target, ``Orders.charge_eq, ``Orders.parity_eq, ``Orders.inversion_sum,
      ``table_theorem] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} passed the axiom check {axioms}"
