# Formal proofs of three papers on emissions caps and climate clubs

This repository is a frozen copy of the Lean 4 proofs cited by Appendix B of three papers by Lionel Grenet:

- *A minority-game model of a capped commons: shadow prices, attainable emissions and own impact*.
- *An emissions cap as an admission rule: maximal safe rules, reserves, deadlines and make-up*.
- *Joining a climate club: stable coalitions, safe seeding, supply networks and self-financing*.

Their identifiers will be added to this file once they are announced; a tagged release cited by the papers does not change.

The 76 files in `ThesePlanetaire/` are copied without change from commit `dc6a9d0` of the author's thesis repository: 75 are the modules that the cited statements import, directly or not, and `SymmetricClub.lean` adds the corollaries described below. The root file `ThesePlanetaire.lean` imports exactly these modules. Comments in the source files are in French.

## Version 1.1.0

- The files are those of the thesis repository built with Lean 4.35.0. Seventeen of the 75 files of version 1.0.0 differ from it, only in proofs and in five `Fintype` instances written out instead of derived, changes made when the thesis repository moved to these versions; no statement changes.
- `SymmetricClub.lean` is new (see the last section).
- The list of cited declarations below covers every theorem named in Appendix B of the current editions of the three papers (293 declarations); version 1.0.0 listed 101 of them.
- Version 1.0.0 remains available under its own DOI.

## What is claimed

Only the declarations listed below, those cited by Appendix B of the three papers, are claimed as formal counterparts of results of the papers; Appendix B of each paper states the differences between the paper and the formal statements. The other declarations in these files are dependencies or earlier work of the thesis and carry no claim. Some definitions are documentary: in particular, Section 5 of `ThesePlanetaire/EndAnchor.lean` (traces and a conditional Boltzmann measure) is not used by the papers, and the normalisation announced in its comments does not hold for these definitions, since the empty trace is counted in the denominator but not in the numerator.

## Build

Lean `leanprover/lean4:v4.35.0`, Mathlib revision `56a00585` (`lake-manifest.json`).

```
lake exe cache get
lake build
lake env lean Axioms.lean   # axioms of every cited declaration
```

Every declaration listed in `Axioms.lean` (the 293 cited declarations and the 7 corollaries) depends at most on the axioms `propext`, `Classical.choice` and `Quot.sound`; no `sorry` is used.

## Licence

MIT (`LICENSE`). `ThesePlanetaire/FourierMotzkinEconCS.lean` is copied from the EconCSLib library under the Apache License 2.0, with a header and the renaming of an unused argument (`licenses/`).

## Declarations cited by Appendix B, by paper and module

### P12: *A minority-game model of a capped commons: shadow prices, attainable emissions and own impact*

- `EconCSLib`: `EconCSLib.LinearAlgebra.theorem_of_alternative`
- `GuardSupervisor`: `GuardSupervisor.cast_pureEmit_sum`
- `MeasureFibration`: `MeasureFibration.capFeasible_iff_no_density`, `MeasureFibration.capFeasible_iff_not_cert`, `MeasureFibration.consInst_cert`, `MeasureFibration.consInst_fiberwise`, `MeasureFibration.consInst_infeasible`, `MeasureFibration.exists_H_zero_iff`, `MeasureFibration.load_band`, `MeasureFibration.load_eq`, `MeasureFibration.minLoad_le_load`, `MeasureFibration.not_capFeasible_of_cert`, `MeasureFibration.stockInst_infeasible`, `MeasureFibration.stock_capFeasible_iff`, `MeasureFibration.stock_infeasible_iff`, `MeasureFibration.stock_measure_cannot`
- `MinorityMeasures`: `MinorityMeasures.att_cast`, `MinorityMeasures.attendanceF_eq_load`, `MinorityMeasures.attendance_odd`, `MinorityMeasures.cumF_ge_sum_minLoad`, `MinorityMeasures.cum_cast`, `MinorityMeasures.dynF_stock_cannot`, `MinorityMeasures.eta0_from_aggregateF`, `MinorityMeasures.eta1_from_aggregate_of_unit`, `MinorityMeasures.eta1_from_recordsF`, `MinorityMeasures.eta1_not_from_aggregateF`, `MinorityMeasures.frozen_cum_ge`, `MinorityMeasures.frozen_cum_linear`, `MinorityMeasures.herd_tradeoffF`, `MinorityMeasures.one_le_abs_att`, `MinorityMeasures.pair_eta0_fixed`, `MinorityMeasures.pair_eta1_cum`, `MinorityMeasures.step_cast`, `MinorityMeasures.traj_cast`
- `MinorityOwnImpact`: `MinorityOwnImpact.eta1_not_from_aggregateN`
- `MinorityWitness`: `MinorityWitness.herd_eta0_att`, `MinorityWitness.herd_eta0_cum_bounded`, `MinorityWitness.herd_eta0_periodic`, `MinorityWitness.herd_eta1_att`, `MinorityWitness.herd_eta1_cum`, `MinorityWitness.herd_eta1_frozen`, `MinorityWitness.herd_tradeoff`
- `SelfImpactLedger`: `SelfImpactLedger.eta0_from_aggregate`, `SelfImpactLedger.eta1_from_records`, `SelfImpactLedger.eta1_not_from_aggregate`, `SelfImpactLedger.gAB_same_observables`
- `SoftGate`: `SoftGate.valve_overshoot_ge`, `SoftGate.valve_overshoot_pos`

### P11: *An emissions cap as an admission rule: maximal safe rules, reserves, deadlines and make-up*

- `DatedViability`: `DatedViability.V_antitone`, `DatedViability.V_inter_subset`, `DatedViability.V_of_holds`, `DatedViability.V_prod`, `DatedViability.V_subset_Vae`, `DatedViability.ae_strict`, `DatedViability.ci_subset_V`, `DatedViability.ci_subset_kernel`, `DatedViability.effective_date`, `DatedViability.forall_horizon_iff`, `DatedViability.forall_horizon_iff_tenable`, `DatedViability.holds_action_mem`, `DatedViability.holds_succ`, `DatedViability.joint_strict`, `DatedViability.kernel_ci`, `DatedViability.m3a_two_periods`, `DatedViability.mem_V_iff`, `DatedViability.mem_tenableD_iff`, `DatedViability.resD_const_iff`, `DatedViability.resD_stock_iff`, `DatedViability.res_tenableD`, `DatedViability.tenableD_subset_res`, `DatedViability.tickOpF_monotone`, `DatedViability.traj_succ`, `DatedViability.tube_subset_V`
- `DeadlineGuard`: `DeadlineGuard.deferral_strict`, `DeadlineGuard.dlGuard_iff`, `DeadlineGuard.dlGuard_maximal`, `DeadlineGuard.dlGuard_safe`, `DeadlineGuard.dl_k0_iff`, `DeadlineGuard.dl_k1_iff`, `DeadlineGuard.feasible_mono`, `DeadlineGuard.lumps_gap`, `DeadlineGuard.nbReserve_eq_dl_k0`, `DeadlineGuard.stationary_necessary`, `DeadlineGuard.stationary_viable`, `DeadlineGuard.tokNext_tickOpF`
- `EssentialService`: `EssentialService.greedy_starves_fair`, `EssentialService.nbGuardV_admits_service`, `EssentialService.nbGuardV_eq`, `EssentialService.nbGuardV_maximal`, `EssentialService.nbGuardV_maximal_serving`, `EssentialService.nbGuardV_nonblocking`, `EssentialService.nbGuardV_safe`, `EssentialService.nbGuardV_serves`, `EssentialService.nbGuardV_servesWithin`, `EssentialService.reachV_iff`, `EssentialService.resV_necessary`, `EssentialService.servesWithin_nonblocking`, `EssentialService.starvation`, `EssentialService.unrequested_pending`
- `GuardField`: `GuardField.coverageF_iff`, `GuardField.coverage_all_fibers_iff`, `GuardField.fibers_strict`, `GuardField.greedy_blocks`, `GuardField.guardF_maximal`, `GuardField.guardF_safe`, `GuardField.nbGuard_maximal`, `GuardField.nbGuard_nonblocking`, `GuardField.nbGuard_safe`, `GuardField.nb_reserve_necessary`, `GuardField.reachF_cast_iff`, `GuardField.reachF_iff_run`, `GuardField.regenF_unc_empty`, `GuardField.reserveF_ci_iff`, `GuardField.reserveF_iff`, `GuardField.reserveF_maximal`, `GuardField.reserveSetF_ci_iff`, `GuardField.reserveSetF_maximal`, `GuardField.rhoF_le_cap`, `GuardField.stockF_unc_empty`, `GuardField.stock_guard_necessaryF`, `GuardField.tickOpF_cast`, `GuardField.tickOpF_le_cap`, `GuardField.tickOpF_tokens`, `GuardField.topOKF_iff`, `GuardField.uncLoadF_le_uncMassF`, `GuardField.uncMassF_attained`, `GuardField.uncMassF_eq`, `GuardField.uncMassF_natInst`, `GuardField.uncMass_perDraw`, `GuardField.viableF_iff`, `GuardField.xresF_cast_iff`
- `GuardSupervisor`: `GuardSupervisor.flow_reserve_iff`, `GuardSupervisor.guard_maximal`, `GuardSupervisor.guard_safe`, `GuardSupervisor.reach_iff_run`, `GuardSupervisor.regen_reserve_iff`, `GuardSupervisor.regen_unc_empty`, `GuardSupervisor.reserve_ci_iff`, `GuardSupervisor.reserve_maximal`, `GuardSupervisor.stock_guard_necessary`, `GuardSupervisor.stock_unc_empty`, `GuardSupervisor.tickOp_le`, `GuardSupervisor.topOK_flow_iff`, `GuardSupervisor.topOK_regen_iff`, `GuardSupervisor.topOK_stock_iff`
- `JointGuard`: `JointGuard.jointGuard_maximal`, `JointGuard.jointGuard_safe`
- `JointReserve`: `JointReserve.coverageJ_iff`, `JointReserve.coverageJ_max_iff`, `JointReserve.coverageJ_mono`, `JointReserve.jointWorst_not_attained`, `JointReserve.regionC_iff`, `JointReserve.regionJ_iff`, `JointReserve.reserveJ_maximal`, `JointReserve.reserveJ_tenable_iff`, `JointReserve.viableC_iff`, `JointReserve.viableJ_iff`, `JointReserve.viableJ_iff_forall`, `JointReserve.viableJ_nat_iff`
- `MeasureFibration`: `MeasureFibration.stockInst_infeasible`
- `ReserveCoverage`: `ReserveCoverage.coverage_flow_iff`, `ReserveCoverage.coverage_regen_iff`, `ReserveCoverage.coverage_stock_iff`, `ReserveCoverage.reserveSet_ci_iff`, `ReserveCoverage.reserveSet_maximal`, `ReserveCoverage.uncLoad_le_uncMass`, `ReserveCoverage.uncMass_attained`, `ReserveCoverage.uncMass_univ`
- `SoftGate`: `SoftGate.makeup_conservation`, `SoftGate.makeup_debt_band`, `SoftGate.makeup_once_only`, `SoftGate.valve_unbounded`
- `TransferCircuit`: `TransferCircuit.guard_simulates`, `TransferCircuit.issuance_reserve`, `TransferCircuit.net_transfer_iff_central`, `TransferCircuit.stranded_witness`, `TransferCircuit.sum_update_add`, `TransferCircuit.sum_xfer`, `TransferCircuit.transfer_cap`, `TransferCircuit.transfer_conservation`, `TransferCircuit.transfer_misplaced`, `TransferCircuit.transfer_not_maximal`, `TransferCircuit.transfer_reach_le_guard`, `TransferCircuit.transfer_seq_strict`, `TransferCircuit.tstep_other`, `TransferCircuit.tstep_spec`, `TransferCircuit.uncovered_emitters_unc`

### P15: *Joining a climate club: stable coalitions, safe seeding, supply networks and self-financing*

- `AdhesionEquilibria`: `AdhesionEquilibria.PositiveSpillovers.in_mono`, `AdhesionEquilibria.gfp_greatest_std`, `AdhesionEquilibria.isNashStd_iff_of_ne_zero`, `AdhesionEquilibria.iterate_least_std`, `AdhesionEquilibria.lfp_strict_eq_empty_iff`, `AdhesionEquilibria.lfp_strict_least_std`, `AdhesionEquilibria.pareto_gfp_best`, `AdhesionEquilibria.pareto_lfp_worst`, `AdhesionEquilibria.payoff_anti_of_subset`, `AdhesionEquilibria.payoff_mono_of_subset`, `AdhesionEquilibria.revNet_super`, `AdhesionEquilibria.std_unique_iff`, `AdhesionEquilibria.tie_witness`, `AdhesionEquilibria.welfare_reversal`
- `AdhesionGame`: `AdhesionGame.Supermodular.shift`, `AdhesionGame.afterSeed_full`, `AdhesionGame.afterSeed_nash`, `AdhesionGame.afterSeed_subset_gfp`, `AdhesionGame.bistable_witness`, `AdhesionGame.coordGain_super`, `AdhesionGame.drain_enlarges`, `AdhesionGame.gfpBelow_fixed`, `AdhesionGame.gfpBelow_greatest`, `AdhesionGame.gfp_greatest_nash`, `AdhesionGame.gfp_mono_gain`, `AdhesionGame.ignition_all`, `AdhesionGame.isNash_iff_fixed`, `AdhesionGame.iterate_post`, `AdhesionGame.iterate_pre`, `AdhesionGame.lfpAbove_fixed`, `AdhesionGame.lfpAbove_least`, `AdhesionGame.lfp_eq_empty_iff`, `AdhesionGame.lfp_least_nash`, `AdhesionGame.lfp_mono_gain`, `AdhesionGame.mandate_enlarges`, `AdhesionGame.nash_unique_iff`, `AdhesionGame.seed_then_withdraw`
- `AdhesionSafety`: `AdhesionSafety.exists_stable_safe_iff`, `AdhesionSafety.finOf_mono`, `AdhesionSafety.holdout_stock_regen`, `AdhesionSafety.mem_finOf`, `AdhesionSafety.not_mem_adh_iff`, `AdhesionSafety.not_upOK_iff_cohesive`, `AdhesionSafety.regen_minority_safe_majority_unsafe`, `AdhesionSafety.safe_iff`, `AdhesionSafety.safe_mono`, `AdhesionSafety.safety_gap_stock`, `AdhesionSafety.seeding_safe_iff`, `AdhesionSafety.stock_safe_adh_iff`, `AdhesionSafety.supply_bistable_witness`, `AdhesionSafety.supply_lock_in`, `AdhesionSafety.uncMass_anti`
- `BasinTarski`: `BasinTarski.basin_fixed_iff`, `BasinTarski.basin_iterate`, `BasinTarski.basin_lfp_least`, `BasinTarski.basin_witness`, `BasinTarski.mono_above_012`, `BasinTarski.sym_mono_above`, `BasinTarski.sym_not_monotone`
- `ClubFinancing`: `ClubFinancing.border_premium_vanishes`, `ClubFinancing.full_nash_iff_border`, `ClubFinancing.premium_gap_witness`
- `ClubTransfers`: `ClubTransfers.aggregate_threshold`, `ClubTransfers.borderFinanced_iff_budget`, `ClubTransfers.budget_univ`, `ClubTransfers.capped_after_seed`, `ClubTransfers.capped_budget`, `ClubTransfers.capped_full`, `ClubTransfers.capped_gfp`, `ClubTransfers.capped_lfp_widens`, `ClubTransfers.capped_nash`, `ClubTransfers.capped_super`, `ClubTransfers.club_gain_eq`, `ClubTransfers.exists_balanced_iff`, `ClubTransfers.finOf_univ`, `ClubTransfers.financed_seeding_safe`, `ClubTransfers.full_nash_iff_margin`, `ClubTransfers.fund_closed`, `ClubTransfers.fund_exhausted_zero_rate`, `ClubTransfers.fund_perpetuity_iff`, `ClubTransfers.internal_financing_iff`, `ClubTransfers.premium_gap_internal`, `ClubTransfers.robust_financed_iff`, `ClubTransfers.sym_internal_useless`
- `ClubWelfare`: `ClubWelfare.club_netGain_club`, `ClubWelfare.club_pareto_full`, `ClubWelfare.club_spillovers_iff`, `ClubWelfare.club_total_le`, `ClubWelfare.exists_nash_iff_of_upward`, `ClubWelfare.seeding_iff_of_upward`, `ClubWelfare.stick_super`, `ClubWelfare.stick_witness`
- `JointReserve`: `JointReserve.viableC_iff`, `JointReserve.viableJ_nat_iff`
- `JointSafety`: `JointSafety.critical_two_caps`, `JointSafety.exists_stable_jsafe_iff`, `JointSafety.exists_stable_jsafe_iff_forall`, `JointSafety.jsafe_iff`, `JointSafety.jsafe_iff_forall_safe`, `JointSafety.jsafe_mono`, `JointSafety.seeding_jsafe_iff`
- `ReserveCoverage`: `ReserveCoverage.coverage_flow_iff`, `ReserveCoverage.coverage_regen_iff`, `ReserveCoverage.coverage_stock_iff`, `ReserveCoverage.uncMass_univ`
- `RobustIgnition`: `RobustIgnition.coord_tipping`, `RobustIgnition.robust_guarantee`, `RobustIgnition.robust_iff_kernel`, `RobustIgnition.robust_iff_margin`
- `SupplyPropagation`: `SupplyPropagation.down_only_emitters`, `SupplyPropagation.emitters_forced_all`, `SupplyPropagation.feasible_not_propagated`
- `ViabilityKernel`: `ViabilityKernel.viability_kernel_eq_gfp`

## Corollaries added in version 1.1.0

`SymmetricClub.lean` proves corollaries of `BasinTarski` and `ClubFinancing`. They are not cited by Appendix B of the papers at the time of this release.

- `SymmetricClub.retained_iff`: in a symmetric game, a nonempty finite core is retained (no member gains by leaving) if and only if 0 ≤ M(|N| − 1).
- `SymmetricClub.brSet_univ_above`: if M is monotone from rank m on, joining is every player's best response to any coalition that contains a retained core of at least m + 1 members.
- `SymmetricClub.basin_lfp_univ`: under the same assumptions, the least equilibrium containing a retained core is full membership.
- `SymmetricClub.levy_financed_iff`: in a symmetric club that pays w(|X|) to each member and levies b(|X|) on each non-member, payments are financed at the border if and only if the levy covers them at every coalition.
- `SymmetricClub.levy_balance_univ`: at full membership the balance of the levy is −|V| · w(|V|).
- `SymmetricClub.not_financed_of_pos`: in a club with nonnegative premiums, a positive premium at full membership is never financed at the border (contrapositive of `ClubFinancing.border_premium_vanishes`).
- `SymmetricClub.three_bookings`: booking the same flows to the member, as a premium only, or as a penalty only gives the same gain from joining.
