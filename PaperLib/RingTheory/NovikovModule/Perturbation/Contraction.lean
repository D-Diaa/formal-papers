module

public import PaperLib.RingTheory.NovikovModule.Perturbation.NeumannSeries
public import TauCeti.Algebra.Homology.Contraction.Perturbation
public import TauCeti.Algebra.Homology.SquareZero

/-!
# Filtered Homological Perturbation on Completed Novikov Modules

Given a linear contraction `c : TauCeti.LinearContraction dM dN` of a square-zero differential
module `(M, dM)` onto `(N, dN)`, the projection and inclusion induce an `R`-linear homology
isomorphism `c.homologyEquiv`. When `M = NovikovModule R F` is a completed Novikov module, `c` is
a special contraction (`TauCeti.LinearSpecialContraction`) whose homotopy `h` has potential shift
at most `Ch`, and a differential perturbation `δ` (`(dM + δ)² = dM²`) has potential shift at most
`Cδ` with `Cδ + Ch < 0`, the composite `δ * h` is strictly potential-contracting. Neumann
invertibility of `1 + δ * h` then yields the filtered homological perturbation contraction
`c.perturbNovikov`, convergent `HasSum`/`tsum` expansions and truncation error bounds for
`c.perturbationSeries δ`, preservation of the shift bound `Ch` by the perturbed homotopy, and the
perturbed homology isomorphism `c.perturbedHomologyEquiv`.

The module closes with active `[Nontrivial]` witnesses on `NovikovModule ℤ negNatPotential`
separating strict potential contraction (`downwardShift`, `negDownwardShift`, with explicit Neumann
inverse evaluation) from shift-`0` endomorphisms (`-LinearMap.id`, where `1 + (-LinearMap.id) = 0`
is not a unit).

## Main declarations

- `TauCeti.LinearContraction.homologyEquiv`,
  `TauCeti.LinearContraction.homologyEquiv_apply_mk`,
  `TauCeti.LinearContraction.homologyEquiv_symm_apply_mk`: homology equivalence induced by any
  linear contraction of a square-zero differential module.
- `TauCeti.LinearSpecialContraction.hasPotentialShift_mul_homotopy`,
  `TauCeti.LinearSpecialContraction.isUnit_one_add_mul_homotopy_of_hasPotentialShift`,
  `TauCeti.LinearSpecialContraction.hasPotentialShift_perturbationSeries`,
  `TauCeti.LinearSpecialContraction.summable_perturbationSeries_terms`,
  `TauCeti.LinearSpecialContraction.hasSum_perturbationSeries_apply`,
  `TauCeti.LinearSpecialContraction.perturbationSeries_apply_eq_tsum`,
  `TauCeti.LinearSpecialContraction.perturbationSeries_apply_sub_sum_mem_potentialFiltration`,
  `TauCeti.LinearSpecialContraction.perturbNovikov`,
  `TauCeti.LinearSpecialContraction.hasPotentialShift_perturbNovikov_homotopy`,
  `TauCeti.LinearSpecialContraction.perturbedHomologyEquiv`: filtered homological perturbation of
  special contractions on completed Novikov modules whenever $C_\delta + C_h < 0$, together with
  the induced homology isomorphism when $d_M^2 = 0$.
- `TauCeti.NovikovModule.downwardShift`, `TauCeti.NovikovModule.negDownwardShift`,
  `TauCeti.NovikovModule.hasPotentialShift_downwardShift`,
  `TauCeti.NovikovModule.isStrictlyContracting_negDownwardShift`,
  `TauCeti.NovikovModule.ringInverse_one_add_negDownwardShift_single_val`,
  `TauCeti.NovikovModule.hasPotentialShift_neg_id`,
  `TauCeti.NovikovModule.not_isStrictlyContracting_neg_id`,
  `TauCeti.NovikovModule.not_isUnit_one_add_neg_id`: nontrivial positive and negative witnesses on
  $\widehat{M}_{\mathbb{Z}}(n \mapsto -n)$ separating strict potential contraction from shift-$0$
  maps.
-/

@[expose] public section

namespace TauCeti

/-! ### 1. Homology equivalence of contractions and filtered HPL on Novikov modules -/

namespace LinearContraction

section Homology

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N} (c : LinearContraction dM dN)

/-- Any contraction `c : LinearContraction dM dN` of a square-zero differential module `(M, dM)`
onto `(N, dN)` induces an `R`-linear isomorphism `dM.homology hdM ≃ₗ[R] dN.homology ...`, with
forward map induced by `c.proj` and inverse map induced by `c.incl`. -/
noncomputable def homologyEquiv (hdM : dM ∘ₗ dM = 0) :
    dM.homology hdM ≃ₗ[R] dN.homology (c.dN_comp_dN_eq_zero hdM) :=
  LinearEquiv.ofLinearMap
    (LinearMap.homologyMap c.proj hdM (c.dN_comp_dN_eq_zero hdM) c.proj_comp_dM)
    (LinearMap.homologyMap c.incl (c.dN_comp_dN_eq_zero hdM) hdM c.dM_comp_incl.symm)
    (by
      rw [LinearMap.homologyMap_comp_homologyMap]
      convert LinearMap.homologyMap_id dN (c.dN_comp_dN_eq_zero hdM)
      exact c.proj_comp_incl)
    (by
      rw [LinearMap.homologyMap_comp_homologyMap]
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [LinearMap.id_apply, LinearMap.homologyMap_mk, Submodule.Quotient.eq]
      rw [LinearMap.mem_boundariesInKer]
      refine ⟨-c.homotopy z.1, ?_⟩
      have hz := LinearMap.mem_ker.mp z.2
      have hhom := c.incl_proj_apply z.1
      simp only [Submodule.coe_sub, LinearMap.comp_apply, map_neg]
      rw [hhom, hz, map_zero, sub_zero]
      abel)

/-- Action of `c.homologyEquiv hdM` on homology classes `Submodule.Quotient.mk z`. -/
@[simp]
theorem homologyEquiv_apply_mk (hdM : dM ∘ₗ dM = 0) (z : LinearMap.ker dM) :
    c.homologyEquiv hdM (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨c.proj z.1,
        LinearMap.map_mem_ker_of_comp_eq c.proj c.proj_comp_dM z.2⟩ := by
  simp [homologyEquiv]

/-- Action of `(c.homologyEquiv hdM).symm` on homology classes `Submodule.Quotient.mk w`. -/
@[simp]
theorem homologyEquiv_symm_apply_mk (hdM : dM ∘ₗ dM = 0)
    (w : LinearMap.ker dN) :
    (c.homologyEquiv hdM).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨c.incl w.1,
        LinearMap.map_mem_ker_of_comp_eq c.incl c.dM_comp_incl.symm w.2⟩ := by
  simp [homologyEquiv]

end Homology

end LinearContraction

namespace LinearSpecialContraction

section NovikovPerturbation

variable {R S N : Type*} [Ring R] [AddCommGroup N] [Module R N] {F : S → ℝ}
  {dM : Module.End R (NovikovModule R F)} {dN : Module.End R N}
  (c : LinearSpecialContraction dM dN) (δ : Module.End R (NovikovModule R F))

section ShiftBounds

variable {Ch Cδ : ℝ}
  (hh : NovikovModule.HasPotentialShift c.homotopy Ch)
  (hδ : NovikovModule.HasPotentialShift δ Cδ)
  (hsum : Cδ + Ch < 0)

include hh hδ

/-- The composite `δ * c.homotopy` has potential shift at most `-( -(Cδ + Ch) )`. -/
theorem hasPotentialShift_mul_homotopy :
    NovikovModule.HasPotentialShift (δ * c.homotopy) (-(-(Cδ + Ch))) := by
  simpa only [neg_neg, add_comm Ch Cδ] using hδ.mul hh

include hsum

/-- **Neumann invertibility of `1 + δ * h` in filtered homological perturbation.** If `c.homotopy`
has potential shift at most `Ch` and `δ` has potential shift at most `Cδ` with `Cδ + Ch < 0`, then
`1 + δ * c.homotopy` is a two-sided unit in `Module.End R (NovikovModule R F)`. -/
theorem isUnit_one_add_mul_homotopy_of_hasPotentialShift :
    IsUnit (1 + δ * c.homotopy) :=
  NovikovModule.isUnit_one_add_of_hasPotentialShift_neg (neg_pos.mpr hsum)
    (c.hasPotentialShift_mul_homotopy δ hh hδ)

/-- Under `Cδ + Ch < 0`, the perturbation operator `X = (1 + δ * h)⁻¹ * δ` has potential shift at
most `Cδ`. -/
theorem hasPotentialShift_perturbationSeries :
    NovikovModule.HasPotentialShift (c.perturbationSeries δ) Cδ := by
  rw [perturbationSeries_def]
  have hinv : NovikovModule.HasPotentialShift (Ring.inverse (1 + δ * c.homotopy)) 0 :=
    NovikovModule.hasPotentialShift_ringInverse_one_add (neg_pos.mpr hsum)
      (c.hasPotentialShift_mul_homotopy δ hh hδ)
  simpa only [add_zero] using hinv.mul hδ

/-- Under `Cδ + Ch < 0`, the terms `k ↦ (-(δ * c.homotopy)) ^ k (δ z)` of the perturbation series
are summable in `NovikovModule R F` for every `z`. -/
theorem summable_perturbationSeries_terms (z : NovikovModule R F) :
    Summable (fun k : ℕ ↦ ((-(δ * c.homotopy)) ^ k) (δ z)) :=
  NovikovModule.summable_neg_pow_apply (neg_pos.mpr hsum)
    (c.hasPotentialShift_mul_homotopy δ hh hδ) (δ z)

/-- `HasSum` expansion of `c.perturbationSeries δ z` as `∑ k, (-(δ * c.homotopy)) ^ k (δ z)`. -/
theorem hasSum_perturbationSeries_apply (z : NovikovModule R F) :
    HasSum (fun k : ℕ ↦ ((-(δ * c.homotopy)) ^ k) (δ z)) (c.perturbationSeries δ z) := by
  rw [perturbationSeries_def, mul_apply_eq_comp]
  exact NovikovModule.hasSum_ringInverse_one_add_apply (neg_pos.mpr hsum)
    (c.hasPotentialShift_mul_homotopy δ hh hδ) (δ z)

/-- Pointwise `tsum` expansion `c.perturbationSeries δ z = ∑' k : ℕ, (-(δ * c.homotopy)) ^ k (δ z)`
when `Cδ + Ch < 0`. -/
theorem perturbationSeries_apply_eq_tsum (z : NovikovModule R F) :
    c.perturbationSeries δ z = ∑' k : ℕ, ((-(δ * c.homotopy)) ^ k) (δ z) :=
  (c.hasSum_perturbationSeries_apply δ hh hδ hsum z).tsum_eq.symm

/-- **Partial-sum error bound for the perturbation operator.** For `z ∈ potentialFiltration R F D`
and `n : ℕ`, `c.perturbationSeries δ z` differs from its `n`-term partial sum by an element of
`potentialFiltration R F (D + Cδ - n * (-(Cδ + Ch)))`. -/
theorem perturbationSeries_apply_sub_sum_mem_potentialFiltration
    {D : ℝ} {z : NovikovModule R F} (hz : z ∈ NovikovModule.potentialFiltration R F D) (n : ℕ) :
    c.perturbationSeries δ z -
        ∑ k ∈ Finset.range n, ((-(δ * c.homotopy)) ^ k) (δ z) ∈
      NovikovModule.potentialFiltration R F (D + Cδ - n * (-(Cδ + Ch))) := by
  rw [perturbationSeries_def, mul_apply_eq_comp]
  exact NovikovModule.ringInverse_one_add_apply_sub_sum_mem (neg_pos.mpr hsum)
    (c.hasPotentialShift_mul_homotopy δ hh hδ) (hδ D z hz) n

/-- **Filtered Homological Perturbation on Completed Novikov Modules.** Given a special contraction
`c` of `(NovikovModule R F, dM)` onto `(N, dN)` whose homotopy `h` has potential shift at most `Ch`,
and a differential perturbation `δ` (`(dM + δ)² = dM²`) of potential shift at most `Cδ` with
`Cδ + Ch < 0`, the perturbed data `(i', p', h')` form a special contraction of
`(NovikovModule R F, dM + δ)` onto `(N, c.perturbedDifferential δ)`. -/
noncomputable def perturbNovikov (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) :
    LinearSpecialContraction (dM + δ) (c.perturbedDifferential δ) :=
  c.perturb δ hsq (c.isUnit_one_add_mul_homotopy_of_hasPotentialShift δ hh hδ hsum)

/-- The perturbed inclusion of `c.perturbNovikov` is `c.incl - c.homotopy ∘ₗ X ∘ₗ c.incl`. -/
@[simp]
theorem perturbNovikov_incl (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) :
    (c.perturbNovikov δ hh hδ hsum hsq).incl =
      c.incl - c.homotopy ∘ₗ c.perturbationSeries δ ∘ₗ c.incl := by
  simp [perturbNovikov]

/-- The perturbed projection of `c.perturbNovikov` is `c.proj - c.proj ∘ₗ X ∘ₗ c.homotopy`. -/
@[simp]
theorem perturbNovikov_proj (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) :
    (c.perturbNovikov δ hh hδ hsum hsq).proj =
      c.proj - c.proj ∘ₗ c.perturbationSeries δ ∘ₗ c.homotopy := by
  simp [perturbNovikov]

/-- The perturbed homotopy of `c.perturbNovikov` is `c.homotopy - c.homotopy ∘ₗ X ∘ₗ c.homotopy`. -/
@[simp]
theorem perturbNovikov_homotopy (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) :
    (c.perturbNovikov δ hh hδ hsum hsq).homotopy =
      c.homotopy - c.homotopy ∘ₗ c.perturbationSeries δ ∘ₗ c.homotopy := by
  simp [perturbNovikov]

/-- The perturbed homotopy `h' = h - h ∘ X ∘ h` of `perturbNovikov` again has potential shift at
most `Ch`. -/
theorem hasPotentialShift_perturbNovikov_homotopy
    (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) :
    NovikovModule.HasPotentialShift (c.perturbNovikov δ hh hδ hsum hsq).homotopy Ch := by
  rw [perturbNovikov_homotopy]
  have hX := c.hasPotentialShift_perturbationSeries δ hh hδ hsum
  have hXh : NovikovModule.HasPotentialShift (c.perturbationSeries δ ∘ₗ c.homotopy) 0 :=
    (hX.comp hh).mono (by linarith)
  have hhXh : NovikovModule.HasPotentialShift
      (c.homotopy ∘ₗ c.perturbationSeries δ ∘ₗ c.homotopy) Ch := by
    simpa only [zero_add] using hh.comp hXh
  exact hh.sub hhXh

/-- When `dM ∘ₗ dM = 0`, the filtered perturbation contraction `perturbNovikov` induces an
`R`-linear isomorphism between the homology of `(NovikovModule R F, dM + δ)` and the homology of
`(N, c.perturbedDifferential δ)`. -/
noncomputable def perturbedHomologyEquiv
    (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) (hdM : dM ∘ₗ dM = 0) :
    (dM + δ).homology (hsq.trans hdM) ≃ₗ[R]
      (c.perturbedDifferential δ).homology
        (c.perturbedDifferential_comp_perturbedDifferential_eq_zero δ hsq hdM) :=
  (c.perturbNovikov δ hh hδ hsum hsq).toLinearContraction.homologyEquiv (hsq.trans hdM)

/-- `c.perturbedHomologyEquiv` evaluates on homology classes via the perturbed projection. -/
@[simp]
theorem perturbedHomologyEquiv_apply_mk
    (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) (hdM : dM ∘ₗ dM = 0)
    (z : LinearMap.ker (dM + δ)) :
    c.perturbedHomologyEquiv δ hh hδ hsum hsq hdM (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨(c.perturbNovikov δ hh hδ hsum hsq).proj z.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturbNovikov δ hh hδ hsum hsq).proj_comp_dM z.2⟩ := by
  simp [perturbedHomologyEquiv]

/-- The inverse of `c.perturbedHomologyEquiv` evaluates on homology classes via the perturbed
inclusion. -/
@[simp]
theorem perturbedHomologyEquiv_symm_apply_mk
    (hsq : (dM + δ) ∘ₗ (dM + δ) = dM ∘ₗ dM) (hdM : dM ∘ₗ dM = 0)
    (w : LinearMap.ker (c.perturbedDifferential δ)) :
    (c.perturbedHomologyEquiv δ hh hδ hsum hsq hdM).symm (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨(c.perturbNovikov δ hh hδ hsum hsq).incl w.1,
          LinearMap.map_mem_ker_of_comp_eq _
            (c.perturbNovikov δ hh hδ hsum hsq).dM_comp_incl.symm w.2⟩ := by
  simp [perturbedHomologyEquiv]

end ShiftBounds

end NovikovPerturbation

end LinearSpecialContraction

/-! ### 2. Active `[Nontrivial]` witnesses on `NovikovModule ℤ negNatPotential` -/

namespace NovikovModule

open PaperLib.NovikovModule

section Witnesses

/-- Downward potential-shift operator `T` on `NovikovModule ℤ negNatPotential`, defined by
`(T a).val 0 = 0` and `(T a).val (n + 1) = a.val n`. -/
def downwardShift : Module.End ℤ (NovikovModule ℤ negNatPotential) where
  toFun a := ⟨fun m ↦ match m with | 0 => 0 | n + 1 => a.val n, by
    rw [mem_iff]
    intro C
    refine ((finite_gt a (C + 1)).image Nat.succ).subset ?_
    rintro (_ | n) ⟨ha, hC⟩
    · exact absurd rfl ha
    · refine ⟨n, ⟨ha, ?_⟩, rfl⟩
      simp only [negNatPotential_apply] at hC ⊢
      push_cast at hC
      linarith⟩
  map_add' a b := by
    ext (_ | n) <;> simp
  map_smul' r a := by
    ext (_ | n) <;> simp

/-- The `0`-th coordinate of `downwardShift a` is `0`. -/
@[simp, grind =]
theorem downwardShift_apply_val_zero (a : NovikovModule ℤ negNatPotential) :
    (downwardShift a).val 0 = 0 :=
  rfl

/-- The `(n + 1)`-st coordinate of `downwardShift a` equals `a.val n`. -/
@[simp, grind =]
theorem downwardShift_apply_val_succ (a : NovikovModule ℤ negNatPotential) (n : ℕ) :
    (downwardShift a).val (n + 1) = a.val n :=
  rfl

/-- Negated downward shift `-downwardShift`, so that `1 + negDownwardShift = 1 - downwardShift`. -/
def negDownwardShift : Module.End ℤ (NovikovModule ℤ negNatPotential) :=
  -downwardShift

/-- Unfolding characterization of `negDownwardShift`. -/
theorem negDownwardShift_def : negDownwardShift = -downwardShift := rfl

/-- Evaluating `negDownwardShift` at `a` gives `-downwardShift a`. -/
@[simp, grind =]
theorem negDownwardShift_apply (a : NovikovModule ℤ negNatPotential) :
    negDownwardShift a = -downwardShift a :=
  rfl

/-- The endomorphism ring of `NovikovModule ℤ negNatPotential` is nontrivial. -/
instance instNontrivialEndNegNatPotential :
    Nontrivial (Module.End ℤ (NovikovModule ℤ negNatPotential)) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun f : Module.End ℤ (NovikovModule ℤ negNatPotential) ↦
    (f (single 0 1)).val 0) h
  simp at h0

/-- `downwardShift` lowers potentials by `1`: `HasPotentialShift downwardShift (-1)`. -/
theorem hasPotentialShift_downwardShift : HasPotentialShift downwardShift (-1) := by
  intro D a ha
  rw [mem_potentialFiltration] at ha ⊢
  rintro (_ | n) hn
  · rfl
  · rw [downwardShift_apply_val_succ]
    refine ha n ?_
    simp only [negNatPotential_apply] at hn ⊢
    push_cast at hn
    linarith

/-- `negDownwardShift = -downwardShift` satisfies `HasPotentialShift negDownwardShift (-1)`. -/
theorem hasPotentialShift_negDownwardShift : HasPotentialShift negDownwardShift (-1) :=
  hasPotentialShift_downwardShift.neg

/-- Positive `[Nontrivial]` witness: `negDownwardShift` is strictly potential-contracting on
`NovikovModule ℤ negNatPotential`. -/
theorem isStrictlyContracting_negDownwardShift : IsStrictlyContracting negDownwardShift :=
  ⟨1, zero_lt_one, hasPotentialShift_negDownwardShift⟩

private lemma downwardShift_pow_single_val (k n : ℕ) :
    ((downwardShift ^ k) (single 0 1)).val n = if n = k then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    rcases n with _ | n <;> simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    rcases n with _ | n
    · simp
    · simp [ih n]

/-- Explicit Neumann inverse evaluation on `negDownwardShift = -downwardShift`:
for every `n : ℕ`, the `n`-th coefficient of `(1 + (-downwardShift))⁻¹ (e_0)` equals `1` (the
infinite completed tail `∑_{n ≥ 0} e_n`). -/
theorem ringInverse_one_add_negDownwardShift_single_val (n : ℕ) :
    (Ring.inverse (1 + negDownwardShift) (single 0 1)).val n = 1 := by
  have hrem := ringInverse_one_add_apply_sub_sum_mem zero_lt_one hasPotentialShift_negDownwardShift
    (a := single 0 1) (D := 0)
    (by
      rw [mem_potentialFiltration]
      rintro (_ | m) hm
      · simp at hm
      · simp [single_val])
    (n + 1)
  have hvanish :
      (Ring.inverse (1 + negDownwardShift) (single 0 1) -
        ∑ k ∈ Finset.range (n + 1), ((-negDownwardShift) ^ k) (single 0 1)).val n = 0 := by
    refine mem_potentialFiltration.mp hrem n ?_
    rw [negNatPotential_apply]
    push_cast
    linarith
  have hneg : -negDownwardShift = downwardShift := by
    rw [negDownwardShift_def, neg_neg]
  rw [Submodule.coe_sub, Pi.sub_apply, sub_eq_zero] at hvanish
  rw [hvanish, hneg]
  simp [Finset.sum_apply, downwardShift_pow_single_val]

/-- Negative `[Nontrivial]` witness: `-LinearMap.id` on `NovikovModule ℤ negNatPotential` has
potential shift `0`. -/
theorem hasPotentialShift_neg_id :
    HasPotentialShift (-LinearMap.id :
      Module.End ℤ (NovikovModule ℤ negNatPotential)) 0 :=
  HasPotentialShift.id.neg

/-- Negative `[Nontrivial]` witness: `-LinearMap.id` on `NovikovModule ℤ negNatPotential` is
not strictly potential-contracting, separating `HasPotentialShift · 0` from
`IsStrictlyContracting`. -/
theorem not_isStrictlyContracting_neg_id :
    ¬ IsStrictlyContracting (-LinearMap.id :
      Module.End ℤ (NovikovModule ℤ negNatPotential)) := by
  rintro ⟨η, hη, hshift⟩
  have h0 : single 0 (1 : ℤ) ∈ potentialFiltration ℤ negNatPotential 0 := by
    rw [mem_potentialFiltration]
    rintro (_ | n) hn
    · simp at hn
    · simp [single_val]
  have h1 := mem_potentialFiltration.mp (hshift 0 (single 0 1) h0) 0 (by simp [hη])
  simp at h1

/-- Sharpness of the strict contraction hypothesis `η > 0`: for the shift-`0` operator
`T = -LinearMap.id` on `NovikovModule ℤ negNatPotential`, `1 + T = 0` is not a unit in
`Module.End ℤ (NovikovModule ℤ negNatPotential)`. -/
theorem not_isUnit_one_add_neg_id :
    ¬ IsUnit (1 + (-LinearMap.id :
      Module.End ℤ (NovikovModule ℤ negNatPotential))) := by
  intro hu
  have hzero : (1 + (-LinearMap.id :
      Module.End ℤ (NovikovModule ℤ negNatPotential))) = 0 := by
    ext a n
    simp
  rw [hzero, Module.End.isUnit_iff] at hu
  obtain ⟨a, ha⟩ := hu.2 (single 0 1)
  have hval := congrArg (fun x : NovikovModule ℤ negNatPotential ↦ x.val 0) ha
  simp at hval

end Witnesses

end NovikovModule

end TauCeti
