module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.HolonomicDModule.GabberBernsteinCore.RoosDualComplex

import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Equivalence
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Module

/-!
# Sharp Nonvanishing of Dual Cohomology at Minimal Support Codimension

Proves sharp nonvanishing of `PaperLib.WeylAlgebra.DualCohom init (2 * Fintype.card σ - d)` for
any nontrivial finite `WeylAlgebra K σ`-module equipped with a good Bernstein filtration `init.Γ`
whose associated graded module has Krull dimension `d` under standard Lean axioms, by localizing
the transpose-twisted associated graded dual complex at a minimal prime of maximal support
dimension.

## Main definitions
- None (operates on `PaperLib.WeylAlgebra.FilteredFreeResolution` and
  `PaperLib.WeylAlgebra.DualCohom`).

## Main results
- `PaperLib.WeylAlgebra.nontrivial_associatedGradedModule_of_nontrivial`: nontriviality of the
  associated graded module for any exhaustive filtration on a nontrivial module.
- `PaperLib.WeylAlgebra.exists_minimalPrime_dim_eq`: existence of a minimal prime of
  `Module.annihilator P N` realizing `Module.supportDim P N` with complementary height over a
  finite-type domain `P`.
- `PaperLib.WeylAlgebra.nontrivial_dualCohom_of_supportDim`: sharp nonvanishing of
  `PaperLib.WeylAlgebra.DualCohom init (2 * Fintype.card σ - d)` at graded support dimension `d`.

## References
* J.-E. Björk, *Rings of Differential Operators*, North-Holland, 1979.
* M. Kashiwara, *D-Modules and Microlocal Calculus*, Amer. Math. Soc., 2003.
* A. Borel et al., *Algebraic D-Modules*, Academic Press, 1987.
-/

public section

open WeylAlgebra CategoryTheory Algebra.Filtration
open scoped DirectSum Pointwise Polynomial

namespace PaperLib.WeylAlgebra

/-! ### Sharp Nonvanishing at the Minimal Codimension Prime -/

section SharpNonvanishing

universe u
variable {K σ : Type u} [Field K] [CharZero K] [Fintype σ]

omit [CharZero K] [Fintype σ] in
/-- A nontrivial module equipped with an exhaustive filtration has a nontrivial associated graded
module. -/
theorem nontrivial_associatedGradedModule_of_nontrivial {N : Type u} [AddCommGroup N]
    [Module K N] [Module (WeylAlgebra K σ) N] (Γ : ℕ → Submodule K N)
    [IsModuleFiltration (bernsteinFiltration K σ) (prev (bernsteinFiltration K σ)) Γ
      (modulePrev Γ)]
    [IsExhaustiveModule Γ] [Nontrivial N] : Nontrivial (AssociatedGradedModule Γ) := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  have hbot : ∀ m, Γ m = ⊥ := fun m ↦ by
    induction m with
    | zero =>
      rw [eq_bot_iff]; intro x hx
      have h0 : moduleSymbol Γ 0 ⟨x, hx⟩ = 0 := Subsingleton.elim _ 0
      rwa [moduleSymbol_eq_zero_iff, modulePrev_zero] at h0
    | succ m ih =>
      rw [eq_bot_iff]; intro x hx
      have h0 : moduleSymbol Γ (m + 1) ⟨x, hx⟩ = 0 := Subsingleton.elim _ 0
      rw [moduleSymbol_eq_zero_iff, modulePrev_succ, ih] at h0; exact h0
  obtain ⟨x, hx0⟩ := exists_ne (0 : N); obtain ⟨m, hm⟩ := exists_mem_module Γ x
  rw [hbot m, Submodule.mem_bot] at hm; exact hx0 hm

private noncomputable def grDualDiff (init : FilteredFreeResolution K σ) {k : ℕ}
    (hk : k ≤ 2 * Fintype.card σ + 1) :
    AssociatedGradedModule (init.dualFilt k) →ₗ[AssociatedGraded (bernsteinFiltration K σ)]
      AssociatedGradedModule (init.dualFilt (k + 1)) :=
  mapAssociatedGradedModule (bernsteinFiltration K σ) (init.dualDiffD_filtered hk)

private theorem grDualDiff_apply_deg (init : FilteredFreeResolution K σ) {k : ℕ}
    (hk : k ≤ 2 * Fintype.card σ + 1) (x : AssociatedGradedModule (init.dualFilt k)) (m : ℕ) :
    grDualDiff init hk (DirectSum.of (GradedModulePiece (init.dualFilt k)) m (x m)) =
      DirectSum.of (GradedModulePiece (init.dualFilt (k + 1))) m
        ((grDualDiff init hk x) m) := by
  obtain ⟨φ, hφ⟩ := modulePrincipalSymbol_surjective (init.dualFilt k) m (x m)
  rw [← hφ, ← DirectSum.lof_eq_of K, lof_modulePrincipalSymbol, grDualDiff,
    mapAssociatedGradedModule_moduleSymbol, ← lof_modulePrincipalSymbol, DirectSum.lof_eq_of K]
  congr 1; rw [mapAssociatedGradedModule_apply_deg, ← hφ, mapGradedModulePiece_principalSymbol]

private theorem grDualDiff_mem_ker_of (init : FilteredFreeResolution K σ) {k : ℕ}
    (hk : k ≤ 2 * Fintype.card σ + 1) {x : AssociatedGradedModule (init.dualFilt k)}
    (hx : grDualDiff init hk x = 0) (m : ℕ) :
    grDualDiff init hk (DirectSum.of (GradedModulePiece (init.dualFilt k)) m (x m)) = 0 := by
  rw [grDualDiff_apply_deg, hx, DirectSum.zero_apply, map_zero]

private noncomputable def grPrevIm (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 1) :
    Submodule (AssociatedGraded (bernsteinFiltration K σ))
      (AssociatedGradedModule (init.dualFilt j)) :=
  match j with
  | 0 => ⊥
  | k + 1 => LinearMap.range (grDualDiff init (by omega : k ≤ 2 * Fintype.card σ + 1))

private theorem grDualToResP_mem (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 1) (x : LinearMap.ker (grDualDiff init hj)) :
    init.grDualEquiv j x.1 ∈
      (init.resP.dualDiff (AssociatedGraded (bernsteinFiltration K σ)) j).ker := by
  rw [AddMonoidHom.mem_ker]
  change (init.grDualEquiv j x.1).comp (init.resP.diff j) = 0
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, init.resP_diff_eq j, ← init.grDualEquiv_comm hj x.1 v]
  change init.grDualEquiv (j + 1) (grDualDiff init hj x.1) v = 0
  rw [LinearMap.mem_ker.mp x.2, map_zero, LinearMap.zero_apply]

private noncomputable def grDualToResP (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 1) :
    LinearMap.ker (grDualDiff init hj) →ₛₗ[(transposeGradedEquiv K σ).toRingHom]
      init.resP.Cohomology (AssociatedGraded (bernsteinFiltration K σ)) j where
  toFun x := QuotientAddGroup.mk ⟨init.grDualEquiv j x.1, grDualToResP_mem init hj x⟩
  map_add' a b :=
    (congrArg QuotientAddGroup.mk (Subtype.ext (map_add _ _ _))).trans
      (QuotientAddGroup.mk_add _ _ _)
  map_smul' r x := by
    change QuotientAddGroup.mk ⟨init.grDualEquiv j (r • x).1, grDualToResP_mem init hj _⟩ =
      init.resP.postCohom (transposeGradedEquiv K σ r • LinearMap.id) j
        (QuotientAddGroup.mk ⟨init.grDualEquiv j x.1, grDualToResP_mem init hj x⟩)
    rw [InductiveResolution.postCohom_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (LinearMap.ext fun v ↦ ?_))
    dsimp only
    rw [Submodule.coe_smul, map_smulₛₗ, LinearMap.comp_apply]
    rfl

private theorem grDualToResP_surj (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 1) : Function.Surjective (grDualToResP init hj) := by
  intro c; obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk_surjective c
  let x := (init.grDualEquiv j).symm ψ.1
  have hx : x ∈ LinearMap.ker (grDualDiff init hj) := by
    rw [LinearMap.mem_ker]; apply (init.grDualEquiv (j + 1)).injective; rw [map_zero]
    refine LinearMap.ext fun v ↦ ?_
    rw [grDualDiff, init.grDualEquiv_comm hj x v, ← LinearMap.comp_apply, ← init.resP_diff_eq j]
    dsimp only [x]; rw [(init.grDualEquiv j).apply_symm_apply]
    exact LinearMap.congr_fun (AddMonoidHom.mem_ker.mp ψ.2) v
  exact ⟨⟨x, hx⟩, congrArg QuotientAddGroup.mk (Subtype.ext
    ((init.grDualEquiv j).apply_symm_apply ψ.1))⟩

private theorem grDualToResP_eq_zero_iff (init : FilteredFreeResolution K σ) {j : ℕ}
    (hj : j ≤ 2 * Fintype.card σ + 1) (x : LinearMap.ker (grDualDiff init hj)) :
    grDualToResP init hj x = 0 ↔ x.1 ∈ grPrevIm init hj := by
  have h0 : grDualToResP init hj x = 0 ↔
      (QuotientAddGroup.mk ⟨init.grDualEquiv j x.1, grDualToResP_mem init hj x⟩ :
        (init.resP.dualDiff (AssociatedGraded (bernsteinFiltration K σ)) j).ker ⧸
          (init.resP.prevDualRange (AssociatedGraded (bernsteinFiltration K σ)) j).comap
            (init.resP.dualDiff (AssociatedGraded (bernsteinFiltration K σ)) j).ker.subtype) =
        0 := Iff.rfl
  rw [h0, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_comap, AddSubgroup.coe_subtype]
  cases j with
  | zero =>
    rw [InductiveResolution.prevDualRange_zero, AddSubgroup.mem_bot, grPrevIm, Submodule.mem_bot]
    constructor
    · intro h; refine (init.grDualEquiv 0).injective ?_; rw [map_zero]; exact h
    · intro h; change (init.grDualEquiv 0) x.1 = 0; rw [h, map_zero]
  | succ k =>
    rw [InductiveResolution.prevDualRange_succ, AddMonoidHom.mem_range, grPrevIm,
      LinearMap.mem_range]
    have hk1 : k ≤ 2 * Fintype.card σ + 1 := by omega
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨(init.grDualEquiv k).symm w, (init.grDualEquiv (k + 1)).injective ?_⟩
      refine LinearMap.ext fun v ↦ ?_
      rw [grDualDiff, init.grDualEquiv_comm hk1, ← LinearMap.comp_apply, ← init.resP_diff_eq k]
      rw [(init.grDualEquiv k).apply_symm_apply]
      exact LinearMap.congr_fun hw v
    · rintro ⟨y, hy⟩
      refine ⟨init.grDualEquiv k y, LinearMap.ext fun v ↦ ?_⟩
      rw [InductiveResolution.dualDiff_apply, init.resP_diff_eq k, LinearMap.comp_apply,
        ← init.grDualEquiv_comm hk1]
      exact LinearMap.congr_fun (congrArg (init.grDualEquiv (k + 1)) hy) v

private theorem exact_grDualDiff_of_subsingleton (init : FilteredFreeResolution K σ) {k : ℕ}
    (hk : k ≤ 2 * Fintype.card σ + 1)
    (hsub : Subsingleton (Abelian.Ext.{u}
      (ModuleCat.of (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGradedModule init.Γ))
      (ModuleCat.of (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGraded (bernsteinFiltration K σ))) k)) :
    ∀ x ∈ LinearMap.ker (grDualDiff init hk), x ∈ grPrevIm init hk := by
  obtain ⟨eE⟩ :=
    init.resP.exists_cohomLinearEquivExt (AssociatedGraded (bernsteinFiltration K σ)) k
  have _ : Subsingleton
      (init.resP.Cohomology (AssociatedGraded (bernsteinFiltration K σ)) k) :=
    eE.toEquiv.subsingleton_congr.mpr hsub
  intro x hx
  exact (grDualToResP_eq_zero_iff init hk ⟨x, hx⟩).mp
    (Subsingleton.elim (grDualToResP init hk ⟨x, hx⟩) 0)

private theorem mem_dualRangePrev_degree_exact (init : FilteredFreeResolution K σ) {k : ℕ}
    (hk : k ≤ 2 * Fintype.card σ)
    (hex : ∀ x ∈ LinearMap.ker (grDualDiff init (by omega : k ≤ 2 * Fintype.card σ + 1)),
      x ∈ grPrevIm init (by omega : k ≤ 2 * Fintype.card σ + 1)) :
    ∀ (t m q : ℕ) (ψ : DualHom K σ (Fin (init.itR k) → WeylAlgebra K σ)),
      m = q + t → ψ ∈ init.dualFilt k m → init.dualDiffD k ψ ∈ init.dualFilt (k + 1) q →
        ∃ u ∈ init.dualFilt k q, init.dualDiffD k u = init.dualDiffD k ψ := by
  intro t; induction t with
  | zero => intro m q ψ hm hψ _; subst hm; exact ⟨ψ, hψ, rfl⟩
  | succ t ih =>
    intro m q ψ hm hψ hd
    have hq_le : q ≤ m - 1 := by omega
    have hm_succ : m = (m - 1) + 1 := by omega
    have hker : moduleSymbol (init.dualFilt k) m ⟨ψ, hψ⟩ ∈
        LinearMap.ker (grDualDiff init (by omega : k ≤ 2 * Fintype.card σ + 1)) := by
      rw [LinearMap.mem_ker, grDualDiff, mapAssociatedGradedModule_moduleSymbol,
        moduleSymbol_eq_zero_iff]
      change init.dualDiffD k ψ ∈ modulePrev (init.dualFilt (k + 1)) m
      rw [hm_succ, modulePrev_succ]; exact init.dualFilt_mono (k + 1) hq_le hd
    have him := hex _ hker
    cases k with
    | zero =>
      rw [grPrevIm, Submodule.mem_bot, moduleSymbol_eq_zero_iff] at him
      have hψ' : ψ ∈ init.dualFilt 0 (m - 1) := by
        change ψ ∈ modulePrev (init.dualFilt 0) m at him; rwa [hm_succ, modulePrev_succ] at him
      exact ih (m - 1) q ψ (by omega) hψ' hd
    | succ k' =>
      rw [grPrevIm, LinearMap.mem_range] at him; obtain ⟨y, hy⟩ := him
      obtain ⟨u', hu'm, hu'⟩ : ∃ (u' : DualHom K σ (Fin (init.itR k') → WeylAlgebra K σ))
          (hu'm : u' ∈ init.dualFilt k' m),
          modulePrincipalSymbol (init.dualFilt k') m ⟨u', hu'm⟩ = y m :=
        let ⟨u, hu⟩ := modulePrincipalSymbol_surjective (init.dualFilt k') m (y m)
        ⟨u.1, u.2, hu⟩
      have hdu' : init.dualDiffD k' u' ∈ init.dualFilt (k' + 1) m :=
        ((isFilteredLinearMap_iff _ _ _).mp (init.dualDiffD_filtered (by omega))) m hu'm
      have hsym_eq : moduleSymbol (init.dualFilt (k' + 1)) m
          ⟨ψ - init.dualDiffD k' u', sub_mem hψ hdu'⟩ = 0 := by
        rw [show (⟨ψ - init.dualDiffD k' u', sub_mem hψ hdu'⟩ : init.dualFilt (k' + 1) m) =
          ⟨ψ, hψ⟩ - ⟨init.dualDiffD k' u', hdu'⟩ from rfl, map_sub, sub_eq_zero]
        have hcomp : grDualDiff init (by omega : k' ≤ 2 * Fintype.card σ + 1)
            (DirectSum.of (GradedModulePiece (init.dualFilt k')) m (y m)) =
            moduleSymbol (init.dualFilt (k' + 1)) m ⟨ψ, hψ⟩ := by
          rw [grDualDiff_apply_deg, hy, ← lof_modulePrincipalSymbol, DirectSum.lof_eq_of K]
          exact congrArg (DirectSum.of _ m) (by
            change DirectSum.of (GradedModulePiece (init.dualFilt (k' + 1))) m _ m = _
            rw [DirectSum.of_eq_same])
        rw [← hcomp, ← hu', ← DirectSum.lof_eq_of K, lof_modulePrincipalSymbol, grDualDiff,
          mapAssociatedGradedModule_moduleSymbol]
      rw [moduleSymbol_eq_zero_iff] at hsym_eq
      have hψ' : ψ - init.dualDiffD k' u' ∈ init.dualFilt (k' + 1) (m - 1) := by
        change ψ - init.dualDiffD k' u' ∈ modulePrev (init.dualFilt (k' + 1)) m at hsym_eq
        rwa [hm_succ, modulePrev_succ] at hsym_eq
      have hd' : init.dualDiffD (k' + 1) (ψ - init.dualDiffD k' u') =
          init.dualDiffD (k' + 1) ψ := by
        rw [map_sub, show init.dualDiffD (k' + 1) (init.dualDiffD k' u') = 0 from
          LinearMap.mem_ker.mp (dualRangePrev_le_dualKer init (k' + 1) ⟨u', rfl⟩), sub_zero]
      obtain ⟨v, hvq, hvd⟩ := ih (m - 1) q (ψ - init.dualDiffD k' u') (by omega) hψ'
        (hd'.symm ▸ hd)
      exact ⟨v, hvq, hvd.trans hd'⟩

omit [CharZero K] in
/-- For a nontrivial finite module `N` over a finite-type domain `P` of Krull dimension `n`,
there exists a minimal prime `p` of `ann(N)` attaining `supportDim P N = d` with height `n - d`. -/
theorem exists_minimalPrime_dim_eq (P : Type u) [CommRing P] [IsDomain P]
    [Algebra K P] [Algebra.FiniteType K P] {n : ℕ}
    (hd : ringKrullDim P = (n : WithBot ℕ∞)) (N : Type u) [AddCommGroup N] [Module P N]
    [Module.Finite P N] [Nontrivial N] :
    ∃ (d : ℕ) (p : Ideal P), p.IsPrime ∧ d ≤ n ∧ Module.supportDim P N = (d : WithBot ℕ∞) ∧
      p ∈ (Module.annihilator P N).minimalPrimes ∧ p.height = ((n - d : ℕ) : ℕ∞) := by
  have _ : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing K P
  have _ : FiniteRingKrullDim P := TauCeti.finiteRingKrullDim_of_finiteType K P
  obtain ⟨d, hdim⟩ := Module.exists_supportDim_eq_natCast (R := P) (M := N)
  have hle : Module.supportDim P N ≤ (n : WithBot ℕ∞) := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator, ← hd, ringKrullDim_quotient,
      ringKrullDim]
    exact Order.krullDim_le_of_strictMono Subtype.val (fun _ _ h ↦ h)
  have hd_le : d ≤ n := by exact_mod_cast hdim ▸ hle
  have hchain : ∃ ch : LTSeries (PrimeSpectrum (P ⧸ Module.annihilator P N)), ch.length = d := by
    by_contra hnone; push Not at hnone
    cases d with
    | zero =>
      have hann : Module.annihilator P N ≠ ⊤ := fun htop ↦ by
        obtain ⟨x, hx⟩ := exists_ne (0 : N)
        exact hx (by
          simpa using Module.mem_annihilator.mp (htop ▸ Submodule.mem_top : (1 : P) ∈ _) x)
      have _ : Nontrivial (P ⧸ Module.annihilator P N) := Ideal.Quotient.nontrivial_iff.mpr hann
      obtain ⟨m, hm⟩ := Ideal.exists_le_maximal (⊥ : Ideal (P ⧸ Module.annihilator P N)) bot_ne_top
      exact hnone (RelSeries.singleton _ ⟨m, hm.1.isPrime⟩) rfl
    | succ d' =>
      have hlt : ∀ ch : LTSeries (PrimeSpectrum (P ⧸ Module.annihilator P N)),
          (ch.length : WithBot ℕ∞) ≤ (d' : WithBot ℕ∞) := fun ch ↦ by
        have h1 : (ch.length : WithBot ℕ∞) ≤ ((d' + 1 : ℕ) : WithBot ℕ∞) := by
          rw [← hdim, Module.supportDim_eq_ringKrullDim_quotient_annihilator]
          exact le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) ch
        have h2 : ch.length ≤ d' + 1 := by exact_mod_cast h1
        exact_mod_cast Nat.le_of_lt_succ (lt_of_le_of_ne h2 (hnone ch))
      have hi : Module.supportDim P N ≤ (d' : WithBot ℕ∞) := by
        rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]; exact iSup_le hlt
      rw [hdim] at hi; exact absurd (by exact_mod_cast hi : d' + 1 ≤ d') (by omega)
  obtain ⟨ch, hch⟩ := hchain
  let q₀ : Ideal P := (ch 0).asIdeal.comap (Ideal.Quotient.mk (Module.annihilator P N))
  have _ : q₀.IsPrime := Ideal.comap_isPrime _ _
  have hq₀ : Module.annihilator P N ≤ q₀ := fun x hx ↦ by
    change Ideal.Quotient.mk (Module.annihilator P N) x ∈ (ch 0).asIdeal
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hx]; exact zero_mem _
  obtain ⟨p, hp_min, hp_le⟩ := Ideal.exists_minimalPrimes_le hq₀
  have _ : p.IsPrime := hp_min.1.1
  have hdim_p : ringKrullDim (P ⧸ p) = (d : WithBot ℕ∞) := by
    apply le_antisymm
    · rw [← hdim, Module.supportDim_eq_ringKrullDim_quotient_annihilator, ringKrullDim_quotient,
        ringKrullDim_quotient]
      exact Order.krullDim_le_of_strictMono (fun r ↦ ⟨r.1, hp_min.1.2.trans r.2⟩) (fun _ _ h ↦ h)
    · rw [← hch, ringKrullDim_quotient]
      let ch' : LTSeries {r : PrimeSpectrum P // p ≤ r.asIdeal} :=
        ⟨ch.length, fun i ↦ ⟨⟨(ch i).asIdeal.comap (Ideal.Quotient.mk _),
            Ideal.comap_isPrime _ _⟩, hp_le.trans (Ideal.comap_mono (ch.monotone (Fin.zero_le i)))⟩,
          fun i ↦ lt_of_le_of_ne (Ideal.comap_mono (ch.step i).le) fun heq ↦
            (ch.step i).ne (PrimeSpectrum.ext (Ideal.comap_injective_of_surjective
              (Ideal.Quotient.mk (Module.annihilator P N)) Ideal.Quotient.mk_surjective heq))⟩
      exact le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) ch'
  obtain ⟨a, b, ha, hb, hab⟩ := height_and_quotient_dim_of_finiteType K P hd p
  have hb_eq : b = d := by exact_mod_cast hb.symm.trans hdim_p
  exact ⟨d, p, inferInstance, hd_le, hdim, hp_min, by rw [ha]; congr 1; omega⟩

private theorem exists_homog_ann_ext_succ (init : FilteredFreeResolution K σ) {j₀ : ℕ}
    (hj₀ : j₀ ≤ 2 * Fintype.card σ)
    (p : Ideal (AssociatedGraded (bernsteinFiltration K σ))) [p.IsPrime]
    (hht : p.height = (j₀ : ℕ∞)) :
    ∃ (d₀ : ℕ) (w : bernsteinFiltration K σ d₀),
      transposeGradedEquiv K σ (symbol (bernsteinFiltration K σ) d₀ w) ∉ p ∧
      ∀ y ∈ LinearMap.ker (grDualDiff init (by omega : j₀ + 1 ≤ 2 * Fintype.card σ + 1)),
        ∃ u, grDualDiff init (by omega : j₀ ≤ 2 * Fintype.card σ + 1) u =
          (symbol (bernsteinFiltration K σ) d₀ w) • y := by
  classical
  let P := AssociatedGraded (bernsteinFiltration K σ); let τ := transposeGradedEquiv K σ
  have _ : IsRegularRing P := isRegularRing_associatedGradedBernstein K σ
  have _ : IsNoetherianRing P := isNoetherianRing_associatedGradedBernstein K σ
  have _ : Module.Finite P (AssociatedGradedModule init.Γ) :=
    ((isGoodModuleFiltration_iff (bernsteinFiltration K σ) init.Γ).mp init.goodN).2
  have _ : Module.Finite P (init.resP.Cohomology P (j₀ + 1)) := finite_resP_cohomology init (j₀ + 1)
  obtain ⟨eE⟩ := init.resP.exists_cohomLinearEquivExt P (j₀ + 1)
  let E := Abelian.Ext.{u} (ModuleCat.of P (AssociatedGradedModule init.Γ)) (ModuleCat.of P P)
    (j₀ + 1)
  have _ : Module.Finite P E := Module.Finite.equiv eE
  have hsub := subLocExt P (AssociatedGradedModule init.Γ) p hht (Nat.lt_succ_self j₀)
  obtain ⟨r, g, hgs⟩ := Module.Finite.exists_fin' P E
  have hsi : ∀ i : Fin r, ∃ si : p.primeCompl, (si : P) • g (Pi.single i 1) = 0 := fun i ↦ by
    have hloc : LocalizedModule.mk (g (Pi.single i 1)) (1 : p.primeCompl) = 0 :=
      @Subsingleton.elim _ hsub _ _
    rw [← LocalizedModule.zero_mk (1 : p.primeCompl), LocalizedModule.mk_eq] at hloc
    obtain ⟨u, hu⟩ := hloc; exact ⟨u, by simpa [Submonoid.smul_def] using hu⟩
  choose si hsi using hsi
  let s : P := ∏ i : Fin r, (si i : P)
  have hs_nmem : s ∉ p := (p.primeCompl.prod_mem fun i _ ↦ (si i).2 : s ∈ p.primeCompl)
  have hs_kill : ∀ e : E, s • e = 0 := fun e ↦ by
    obtain ⟨v, rfl⟩ := hgs e
    rw [show v = ∑ i : Fin r, v i • Pi.single i 1 by ext; simp [Pi.single_apply], map_sum,
      Finset.smul_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_comm s (v i)]
    have hfac : s = (∏ j ∈ Finset.univ.erase i, (si j : P)) * (si i : P) :=
      (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)).symm
    rw [hfac, mul_smul, hsi i, smul_zero, smul_zero]
  let sτ := τ s
  have hsτ_kill : ∀ y ∈ LinearMap.ker
      (grDualDiff init (by omega : j₀ + 1 ≤ 2 * Fintype.card σ + 1)),
      sτ • y ∈ grPrevIm init (by omega : j₀ + 1 ≤ 2 * Fintype.card σ + 1) := fun y hy ↦ by
    have hy' : sτ • y ∈ LinearMap.ker
        (grDualDiff init (by omega : j₀ + 1 ≤ 2 * Fintype.card σ + 1)) :=
      Submodule.smul_mem _ sτ hy
    rw [← grDualToResP_eq_zero_iff init _ ⟨sτ • y, hy'⟩]
    change grDualToResP init _ (sτ • ⟨y, hy⟩) = 0
    rw [map_smulₛₗ]
    change τ sτ • (grDualToResP init _ ⟨y, hy⟩) = 0
    rw [show sτ = τ s from rfl, transposeGradedEquiv_invol]
    apply eE.injective; rw [map_smul, map_zero]; exact hs_kill _
  have hsum := DirectSum.sum_support_of sτ
  have hnot_all : ¬ ∀ d ∈ sτ.support,
      τ (DirectSum.of (GradedPiece (bernsteinFiltration K σ)) d (sτ d)) ∈ p := by
    intro hall
    have hs_mem : s ∈ p := by
      rw [← transposeGradedEquiv_invol K σ s]; change τ sτ ∈ p; rw [← hsum, map_sum]
      exact p.sum_mem hall
    exact hs_nmem hs_mem
  push Not at hnot_all; obtain ⟨d₀, _, hd₀_nmem⟩ := hnot_all
  obtain ⟨w₀, hw₀⟩ := principalSymbol_surjective (bernsteinFiltration K σ) d₀ (sτ d₀)
  have ht_eq : symbol (bernsteinFiltration K σ) d₀ w₀ =
      DirectSum.of (GradedPiece (bernsteinFiltration K σ)) d₀ (sτ d₀) := by
    rw [← lof_principalSymbol, hw₀, DirectSum.lof_eq_of K]
  refine ⟨d₀, w₀, ht_eq ▸ hd₀_nmem, fun y hy ↦ ?_⟩
  rw [← DirectSum.sum_support_of y, Finset.smul_sum]
  suffices hpiece : ∀ m : ℕ, ∃ u_m,
      grDualDiff init (by omega : j₀ ≤ 2 * Fintype.card σ + 1) u_m =
        (symbol (bernsteinFiltration K σ) d₀ w₀) •
          (DirectSum.of (GradedModulePiece (init.dualFilt (j₀ + 1))) m (y m)) by
    choose u_m hu_m using hpiece
    refine ⟨∑ m ∈ y.support, u_m m, ?_⟩
    rw [map_sum]; exact Finset.sum_congr rfl fun m _ ↦ hu_m m
  intro m
  let ym := DirectSum.of (GradedModulePiece (init.dualFilt (j₀ + 1))) m (y m)
  have hym_ker : ym ∈ LinearMap.ker
      (grDualDiff init (by omega : j₀ + 1 ≤ 2 * Fintype.card σ + 1)) :=
    grDualDiff_mem_ker_of init _ hy m
  have hmem := hsτ_kill ym hym_ker
  rw [grPrevIm, LinearMap.mem_range] at hmem; obtain ⟨wm, hwm⟩ := hmem
  obtain ⟨φm, hφm⟩ := modulePrincipalSymbol_surjective (init.dualFilt (j₀ + 1)) m (y m)
  have hym_eq : ym = moduleSymbol (init.dualFilt (j₀ + 1)) m φm := by
    dsimp only [ym]; rw [← lof_modulePrincipalSymbol, hφm, DirectSum.lof_eq_of K]
  have hsum_apply : ∀ (S : Finset ℕ) (f : ℕ → AssociatedGradedModule (init.dualFilt (j₀ + 1))),
      (∑ d ∈ S, f d) (d₀ + m) = ∑ d ∈ S, f d (d₀ + m) := fun S f ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
  have hprod_deg : (sτ • ym) (d₀ + m) =
      ((symbol (bernsteinFiltration K σ) d₀ w₀) • ym) (d₀ + m) := by
    conv_lhs => rw [← hsum, Finset.sum_smul]
    rw [hsum_apply, Finset.sum_eq_single d₀ (fun d _ hd ↦ by
      obtain ⟨wd, hwd⟩ := principalSymbol_surjective (bernsteinFiltration K σ) d (sτ d)
      rw [← DirectSum.lof_eq_of K, ← hwd, lof_principalSymbol, hym_eq, symbol_smul_moduleSymbol,
        ← lof_modulePrincipalSymbol, DirectSum.lof_eq_of K, DirectSum.of_eq_of_ne]
      omega) (fun h ↦ by
      have hs0 : sτ d₀ = 0 := DFinsupp.notMem_support_iff.mp h
      rw [hs0, show DirectSum.of (GradedPiece (bernsteinFiltration K σ)) d₀ 0 = 0 from
        DFinsupp.single_zero _, zero_smul, DirectSum.zero_apply])]
    · rw [ht_eq]
  refine ⟨DirectSum.of (GradedModulePiece (init.dualFilt j₀)) (d₀ + m) (wm (d₀ + m)), ?_⟩
  conv_lhs =>
    rw [grDualDiff_apply_deg, hwm, hprod_deg, hym_eq, symbol_smul_moduleSymbol,
      ← lof_modulePrincipalSymbol, DirectSum.lof_eq_of K, DirectSum.of_eq_same]
  conv_rhs =>
    change (symbol (bernsteinFiltration K σ) d₀ w₀) • ym
    rw [hym_eq, symbol_smul_moduleSymbol, ← lof_modulePrincipalSymbol, DirectSum.lof_eq_of K]

private theorem exists_homog_nontorsion_ext (init : FilteredFreeResolution K σ) {j₀ : ℕ}
    (hj₀ : j₀ ≤ 2 * Fintype.card σ)
    (p : Ideal (AssociatedGraded (bernsteinFiltration K σ))) [p.IsPrime]
    (hp_min : p ∈ (Module.annihilator (AssociatedGraded (bernsteinFiltration K σ))
      (AssociatedGradedModule init.Γ)).minimalPrimes)
    (hht : p.height = (j₀ : ℕ∞)) :
    ∃ (m₀ : ℕ) (ψ₀ : init.dualFilt j₀ m₀), 1 ≤ m₀ ∧
      grDualDiff init (by omega : j₀ ≤ 2 * Fintype.card σ + 1)
        (moduleSymbol (init.dualFilt j₀) m₀ ψ₀) = 0 ∧
      ∀ a : AssociatedGraded (bernsteinFiltration K σ), transposeGradedEquiv K σ a ∉ p →
        a • moduleSymbol (init.dualFilt j₀) m₀ ψ₀ ∉
          grPrevIm init (by omega : j₀ ≤ 2 * Fintype.card σ + 1) := by
  classical
  have _ : IsRegularRing (AssociatedGraded (bernsteinFiltration K σ)) :=
    isRegularRing_associatedGradedBernstein K σ
  have _ : Module.Finite (AssociatedGraded (bernsteinFiltration K σ))
      (AssociatedGradedModule init.Γ) :=
    ((isGoodModuleFiltration_iff (bernsteinFiltration K σ) init.Γ).mp init.goodN).2
  have hnt := nontrivial_ext_of_mem_minimalPrimes_reg
    (AssociatedGraded (bernsteinFiltration K σ)) (AssociatedGradedModule init.Γ) p hp_min j₀ hht
  let P := AssociatedGraded (bernsteinFiltration K σ); let τ := transposeGradedEquiv K σ
  obtain ⟨x₁, x₂, hxne⟩ := hnt
  have hmk_ne : ∃ e₀ : Abelian.Ext.{u} (ModuleCat.of P (AssociatedGradedModule init.Γ))
      (ModuleCat.of P P) j₀, LocalizedModule.mk e₀ (1 : p.primeCompl) ≠ 0 := by
    induction x₁ using LocalizedModule.induction_on with | h a₁ s₁ => ?_
    induction x₂ using LocalizedModule.induction_on with | h a₂ s₂ => ?_
    refine ⟨(s₂ : P) • a₁ - (s₁ : P) • a₂, fun h0 ↦ hxne ?_⟩
    rw [← LocalizedModule.zero_mk (1 : p.primeCompl), LocalizedModule.mk_eq] at h0
    obtain ⟨u, hu⟩ := h0; rw [LocalizedModule.mk_eq]; refine ⟨u, ?_⟩
    simpa [smul_sub, sub_eq_zero, Submonoid.smul_def, smul_smul, mul_comm] using hu
  obtain ⟨e₀, he₀⟩ := hmk_ne
  obtain ⟨eE⟩ := init.resP.exists_cohomLinearEquivExt P j₀
  let e₀' : Abelian.Ext.{u} (ModuleCat.of P (init.resP.N 0)) (ModuleCat.of P P) j₀ := e₀
  have he₀' : LocalizedModule.mk e₀' (1 : p.primeCompl) ≠ 0 := he₀
  obtain ⟨y₀, hy₀⟩ := grDualToResP_surj init (by omega : j₀ ≤ 2 * Fintype.card σ + 1)
    (eE.symm e₀')
  have hy₀_nt : ∀ a : P, τ a ∉ p →
      a • y₀.1 ∉ grPrevIm init (by omega : j₀ ≤ 2 * Fintype.card σ + 1) :=
    fun a ha him ↦ by
    have h0 : grDualToResP init _ (a • y₀) = 0 :=
      (grDualToResP_eq_zero_iff init _ (a • y₀)).mpr him
    rw [map_smulₛₗ] at h0
    change τ a • grDualToResP init _ y₀ = 0 at h0
    rw [hy₀] at h0
    have h1 : (τ a) • e₀' = 0 := by
      have := congrArg eE h0; rwa [map_smul, LinearEquiv.apply_symm_apply, map_zero] at this
    apply he₀'; rw [← LocalizedModule.zero_mk (1 : p.primeCompl), LocalizedModule.mk_eq]
    exact ⟨⟨τ a, ha⟩, by
      dsimp only
      simp only [Submonoid.smul_def, one_smul, smul_zero, h1]⟩
  have hnot_all : ¬ ∀ m ∈ y₀.1.support, ∃ a : P, τ a ∉ p ∧
      a • DirectSum.of (GradedModulePiece (init.dualFilt j₀)) m (y₀.1 m) ∈
        grPrevIm init (by omega : j₀ ≤ 2 * Fintype.card σ + 1) := by
    intro hall
    have hall' : ∀ m : y₀.1.support, ∃ a : P, τ a ∉ p ∧
        a • DirectSum.of (GradedModulePiece (init.dualFilt j₀)) m.1 (y₀.1 m.1) ∈
          grPrevIm init (by omega : j₀ ≤ 2 * Fintype.card σ + 1) := fun m ↦ hall m.1 m.2
    choose am ham using hall'
    let A : P := ∏ m : y₀.1.support, am m
    have hA_nmem : τ A ∉ p := by
      rw [map_prod]; exact p.primeCompl.prod_mem fun m _ ↦ (ham m).1
    have hA_mem : A • y₀.1 ∈ grPrevIm init (by omega : j₀ ≤ 2 * Fintype.card σ + 1) := by
      rw [← DirectSum.sum_support_of y₀.1, Finset.smul_sum]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hfac : A = (∏ k ∈ Finset.univ.erase (⟨m, hm⟩ : y₀.1.support), am k) * am ⟨m, hm⟩ := by
        dsimp only [A]; exact (Finset.prod_erase_mul Finset.univ am (Finset.mem_univ _)).symm
      rw [hfac, mul_smul]
      exact Submodule.smul_mem _ _ (ham ⟨m, hm⟩).2
    exact hy₀_nt A hA_nmem hA_mem
  push Not at hnot_all; obtain ⟨m₀, _, hm₀⟩ := hnot_all
  obtain ⟨ψ₀, hψ₀⟩ := modulePrincipalSymbol_surjective (init.dualFilt j₀) m₀ (y₀.1 m₀)
  have hz₀_eq : moduleSymbol (init.dualFilt j₀) m₀ ψ₀ =
      DirectSum.of (GradedModulePiece (init.dualFilt j₀)) m₀ (y₀.1 m₀) := by
    rw [← lof_modulePrincipalSymbol, hψ₀, DirectSum.lof_eq_of K]
  refine ⟨m₀, ψ₀, ?_, ?_, fun a ha ↦ hz₀_eq ▸ hm₀ a ha⟩
  · by_contra hm0; have hm0_eq : m₀ = 0 := by omega
    subst hm0_eq
    have hbot : ψ₀.1 = 0 :=
      (Submodule.mem_bot K).mp ((init.dualFilt_zero_eq_bot (by omega)).le ψ₀.2)
    have hz0 : DirectSum.of (GradedModulePiece (init.dualFilt j₀)) 0 (y₀.1 0) = 0 := by
      rw [← hz₀_eq, show ψ₀ = 0 from Subtype.ext hbot, map_zero]
    exact hm₀ 1 (by rw [map_one]; exact fun h1 ↦
      Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)) (by
      rw [one_smul, hz0]; exact zero_mem _)
  · rw [hz₀_eq]; exact grDualDiff_mem_ker_of init _ (LinearMap.mem_ker.mp y₀.2) m₀

private theorem nontrivial_dualCohom_of_not_prev (init : FilteredFreeResolution K σ)
    (j : ℕ) (hj : j ≤ 2 * Fintype.card σ)
    (hex : ∀ {k : ℕ} (_hk : k < j),
      ∀ x ∈ LinearMap.ker (grDualDiff init (by omega : k ≤ 2 * Fintype.card σ + 1)),
        x ∈ grPrevIm init (by omega : k ≤ 2 * Fintype.card σ + 1))
    (N : ℕ) (φ : DualHom K σ (Fin (init.itR j) → WeylAlgebra K σ))
    (hφN : φ ∈ init.dualFilt j N) (hφ_ker : φ ∈ dualKer init j)
    (hnsym : moduleSymbol (init.dualFilt j) N ⟨φ, hφN⟩ ∉
      grPrevIm init (by omega : j ≤ 2 * Fintype.card σ + 1)) :
    Nontrivial (DualCohom init j) := by
  cases j with
  | zero =>
    refine ⟨⟨Submodule.Quotient.mk ⟨φ, hφ_ker⟩, 0, fun heq ↦ ?_⟩⟩
    rw [Submodule.Quotient.mk_eq_zero, dualRangePrev_zero, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_bot] at heq
    have hφ0 : φ = 0 := heq
    apply hnsym; rw [show (⟨φ, hφN⟩ : init.dualFilt 0 N) = 0 from Subtype.ext hφ0, map_zero]
    exact zero_mem _
  | succ k' =>
    refine ⟨⟨Submodule.Quotient.mk ⟨φ, hφ_ker⟩, 0, fun heq ↦ ?_⟩⟩
    rw [Submodule.Quotient.mk_eq_zero, dualRangePrev_succ, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_range] at heq
    obtain ⟨ψ, hψ⟩ := heq
    obtain ⟨mψ, hmψ⟩ := exists_mem_module (init.dualFilt k') ψ
    obtain ⟨u, hu, hu_eq⟩ := mem_dualRangePrev_degree_exact init
      (by omega : k' ≤ 2 * Fintype.card σ)
      (fun x hx ↦ hex (by omega : k' < k' + 1) x hx) (max mψ N - N) (max mψ N) N ψ
      (by omega) (init.dualFilt_mono k' (le_max_left _ _) hmψ) (hψ ▸ hφN)
    apply hnsym
    have hsym_eq : moduleSymbol (init.dualFilt (k' + 1)) N ⟨φ, hφN⟩ =
        grDualDiff init (by omega : k' ≤ 2 * Fintype.card σ + 1)
          (moduleSymbol (init.dualFilt k') N ⟨u, hu⟩) := by
      rw [grDualDiff, mapAssociatedGradedModule_moduleSymbol]
      exact moduleSymbol_congr_deg rfl _ _ (hu_eq.trans hψ).symm
    rw [hsym_eq, grPrevIm, LinearMap.mem_range]; exact ⟨_, rfl⟩

private theorem ker_sym_dualDiff (init : FilteredFreeResolution K σ) {j₀ M : ℕ}
    (hj₀ : j₀ ≤ 2 * Fintype.card σ)
    (φ : DualHom K σ (Fin (init.itR j₀) → WeylAlgebra K σ))
    (hdM : init.dualDiffD j₀ φ ∈ init.dualFilt (j₀ + 1) M) :
    moduleSymbol (init.dualFilt (j₀ + 1)) M ⟨init.dualDiffD j₀ φ, hdM⟩ ∈
      LinearMap.ker (grDualDiff init (by omega : j₀ + 1 ≤ 2 * Fintype.card σ + 1)) := by
  rw [LinearMap.mem_ker, grDualDiff, mapAssociatedGradedModule_moduleSymbol,
    moduleSymbol_eq_zero_iff]
  change init.dualDiffD (j₀ + 1) (init.dualDiffD j₀ φ) ∈
    modulePrev (init.dualFilt (j₀ + 1 + 1)) M
  rw [LinearMap.mem_ker.mp (dualRangePrev_le_dualKer init (j₀ + 1) ⟨φ, rfl⟩)]
  exact zero_mem _

private theorem sub_deg_moduleSymbol (init : FilteredFreeResolution K σ) {j₀ Q R : ℕ}
    (hR1 : 1 ≤ R) (hQR : Q ≤ R - 1)
    (a b : DualHom K σ (Fin (init.itR j₀) → WeylAlgebra K σ))
    (ha : a ∈ init.dualFilt j₀ R) (hb : b ∈ init.dualFilt j₀ Q) :
    moduleSymbol (init.dualFilt j₀) R ⟨a - b, sub_mem ha (init.dualFilt_mono j₀
      (hQR.trans (Nat.sub_le _ _)) hb)⟩ = moduleSymbol (init.dualFilt j₀) R ⟨a, ha⟩ := by
  have hR : R = (R - 1) + 1 := by omega
  rw [show (⟨a - b, _⟩ : init.dualFilt j₀ R) =
    ⟨a, ha⟩ - ⟨b, init.dualFilt_mono j₀ (hQR.trans (Nat.sub_le _ _)) hb⟩ from rfl,
    map_sub, sub_eq_self, moduleSymbol_eq_zero_iff]
  change b ∈ modulePrev (init.dualFilt j₀) R; rw [hR, modulePrev_succ]
  exact init.dualFilt_mono j₀ hQR hb

private theorem dualFilt_drop_deg (init : FilteredFreeResolution K σ) {j₀ Q : ℕ}
    (hj₀ : j₀ ≤ 2 * Fintype.card σ)
    (a : DualHom K σ (Fin (init.itR j₀) → WeylAlgebra K σ))
    (ha : init.dualDiffD j₀ a ∈ init.dualFilt (j₀ + 1) (Q + 1))
    (y : AssociatedGradedModule (init.dualFilt j₀))
    (hy : grDualDiff init (by omega : j₀ ≤ 2 * Fintype.card σ + 1) y =
      moduleSymbol (init.dualFilt (j₀ + 1)) (Q + 1) ⟨init.dualDiffD j₀ a, ha⟩) :
    ∃ u ∈ init.dualFilt j₀ (Q + 1), init.dualDiffD j₀ (a - u) ∈ init.dualFilt (j₀ + 1) Q := by
  obtain ⟨u, hu⟩ := modulePrincipalSymbol_surjective (init.dualFilt j₀) (Q + 1) (y (Q + 1))
  refine ⟨u.1, u.2, ?_⟩
  have hdu : init.dualDiffD j₀ u.1 ∈ init.dualFilt (j₀ + 1) (Q + 1) :=
    ((isFilteredLinearMap_iff _ _ _).mp (init.dualDiffD_filtered (by omega))) (Q + 1) u.2
  have h0 : moduleSymbol (init.dualFilt (j₀ + 1)) (Q + 1) ⟨init.dualDiffD j₀ (a - u.1), by
      rw [map_sub]; exact sub_mem ha hdu⟩ = 0 := by
    rw [show (⟨init.dualDiffD j₀ (a - u.1), _⟩ : init.dualFilt (j₀ + 1) (Q + 1)) =
      ⟨init.dualDiffD j₀ a, ha⟩ - ⟨init.dualDiffD j₀ u.1, hdu⟩ from rfl, map_sub, sub_eq_zero]
    have hg : grDualDiff init (by omega : j₀ ≤ 2 * Fintype.card σ + 1)
        (DirectSum.of (GradedModulePiece (init.dualFilt j₀)) (Q + 1) (y (Q + 1))) =
        moduleSymbol (init.dualFilt (j₀ + 1)) (Q + 1) ⟨init.dualDiffD j₀ a, ha⟩ := by
      rw [grDualDiff_apply_deg, hy, ← lof_modulePrincipalSymbol, DirectSum.lof_eq_of K]
      exact congrArg (DirectSum.of _ (Q + 1)) (by
        change DirectSum.of (GradedModulePiece (init.dualFilt (j₀ + 1))) (Q + 1) _ (Q + 1) = _
        rw [DirectSum.of_eq_same])
    rw [← hg, ← hu, ← DirectSum.lof_eq_of K, lof_modulePrincipalSymbol, grDualDiff,
      mapAssociatedGradedModule_moduleSymbol]
  rw [moduleSymbol_eq_zero_iff] at h0
  change init.dualDiffD j₀ (a - u.1) ∈ modulePrev (init.dualFilt (j₀ + 1)) (Q + 1) at h0
  rwa [modulePrev_succ] at h0

private theorem dualFilt_step_r (init : FilteredFreeResolution K σ) {j₀ m₀ d₀ : ℕ}
    (hj₀ : j₀ ≤ 2 * Fintype.card σ) (hm₀_pos : 1 ≤ m₀) (hd₀_pos : 1 ≤ d₀)
    (w₀ : bernsteinFiltration K σ d₀) (ψ₀ : init.dualFilt j₀ m₀)
    (hψ₀_ker : grDualDiff init (by omega : j₀ ≤ 2 * Fintype.card σ + 1)
      (moduleSymbol (init.dualFilt j₀) m₀ ψ₀) = 0)
    (hw₀_ann : ∀ y ∈ LinearMap.ker (grDualDiff init
      (by omega : j₀ + 1 ≤ 2 * Fintype.card σ + 1)),
      ∃ u, grDualDiff init (by omega : j₀ ≤ 2 * Fintype.card σ + 1) u =
        (symbol (bernsteinFiltration K σ) d₀ w₀) • y)
    (r : ℕ) :
    ∃ (φ : DualHom K σ (Fin (init.itR j₀) → WeylAlgebra K σ))
      (hφ : φ ∈ init.dualFilt j₀ (m₀ + r * d₀)),
      init.dualDiffD j₀ φ ∈ init.dualFilt (j₀ + 1) (m₀ + r * d₀ - (r + 1)) ∧
      moduleSymbol (init.dualFilt j₀) (m₀ + r * d₀) ⟨φ, hφ⟩ =
        (symbol (bernsteinFiltration K σ) d₀ w₀) ^ r •
          moduleSymbol (init.dualFilt j₀) m₀ ψ₀ := by
  induction r with
  | zero =>
    refine ⟨ψ₀.1, by simp, ?_, ?_⟩
    · rw [zero_mul, add_zero, zero_add]
      rw [grDualDiff, mapAssociatedGradedModule_moduleSymbol, moduleSymbol_eq_zero_iff]
        at hψ₀_ker
      have hprev_eq : modulePrev (init.dualFilt (j₀ + 1)) m₀ =
          init.dualFilt (j₀ + 1) (m₀ - 1) := by
        conv_lhs => rw [show m₀ = (m₀ - 1) + 1 by omega, modulePrev_succ]
      rw [hprev_eq] at hψ₀_ker
      exact hψ₀_ker
    · rw [pow_zero, one_smul]; exact moduleSymbol_congr_deg (by simp) _ _ rfl
  | succ r ih =>
    obtain ⟨φ, hφ, hd, hsym⟩ := ih
    have hM_ge : r + 1 ≤ m₀ + r * d₀ := by nlinarith
    have hdeg_eq : d₀ + (m₀ + r * d₀) = m₀ + (r + 1) * d₀ := by ring
    have hQ_eq : d₀ + (m₀ + r * d₀ - (r + 1)) = m₀ + (r + 1) * d₀ - (r + 1) := by omega
    let Q := m₀ + (r + 1) * d₀ - (r + 1)
    have hQ_ge1 : 1 ≤ Q := by nlinarith
    have hwφ : w₀.1 • φ ∈ init.dualFilt j₀ (m₀ + (r + 1) * d₀) := by
      rw [← hdeg_eq]; exact SetLike.GradedSMul.smul_mem w₀.2 hφ
    have hdwφ : init.dualDiffD j₀ (w₀.1 • φ) ∈ init.dualFilt (j₀ + 1) ((Q - 1) + 1) := by
      rw [Nat.sub_add_cancel hQ_ge1]; dsimp only [Q]; rw [map_smul, ← hQ_eq]
      exact SetLike.GradedSMul.smul_mem w₀.2 hd
    have hsym_d : moduleSymbol (init.dualFilt (j₀ + 1)) ((Q - 1) + 1)
        ⟨init.dualDiffD j₀ (w₀.1 • φ), hdwφ⟩ =
        symbol (bernsteinFiltration K σ) d₀ w₀ •
          moduleSymbol (init.dualFilt (j₀ + 1)) (m₀ + r * d₀ - (r + 1))
            ⟨init.dualDiffD j₀ φ, hd⟩ := by
      rw [symbol_smul_moduleSymbol]; exact moduleSymbol_congr_deg (by omega) _ _ (by rw [map_smul])
    obtain ⟨y, hy⟩ := hw₀_ann _ (ker_sym_dualDiff init hj₀ φ hd)
    obtain ⟨u, hu, hdu⟩ := dualFilt_drop_deg init hj₀ (w₀.1 • φ) hdwφ y (hy.trans hsym_d.symm)
    have hu_le : (Q - 1) + 1 ≤ m₀ + (r + 1) * d₀ - 1 := by omega
    have hφ' : w₀.1 • φ - u ∈ init.dualFilt j₀ (m₀ + (r + 1) * d₀) :=
      sub_mem hwφ (init.dualFilt_mono j₀ (hu_le.trans (Nat.sub_le _ _)) hu)
    refine ⟨w₀.1 • φ - u, hφ', ?_, ?_⟩
    · rw [show m₀ + (r + 1) * d₀ - (r + 1 + 1) = Q - 1 by omega]; exact hdu
    · rw [sub_deg_moduleSymbol init (by omega) hu_le (w₀.1 • φ) u hwφ hu]
      calc moduleSymbol (init.dualFilt j₀) (m₀ + (r + 1) * d₀) ⟨w₀.1 • φ, hwφ⟩
          = symbol (bernsteinFiltration K σ) d₀ w₀ •
              moduleSymbol (init.dualFilt j₀) (m₀ + r * d₀) ⟨φ, hφ⟩ := by
            rw [symbol_smul_moduleSymbol]; exact moduleSymbol_congr_deg hdeg_eq.symm _ _ rfl
        _ = (symbol (bernsteinFiltration K σ) d₀ w₀) ^ (r + 1) •
              moduleSymbol (init.dualFilt j₀) m₀ ψ₀ := by
            rw [hsym, pow_succ', mul_smul]

/-- **Sharp nonvanishing at codimension `2 * |σ| - d`**: for any filtered free resolution `init`
of a nontrivial finite module `init.N`, there exists `d ≤ 2 * |σ|` equal to
`supportDim (gr(init.Γ))` such that `DualCohom init (2 * |σ| - d)` is nontrivial. -/
theorem nontrivial_dualCohom_of_supportDim (init : FilteredFreeResolution K σ)
    [Nontrivial init.N] :
    ∃ d : ℕ, d ≤ 2 * Fintype.card σ ∧
      Module.supportDim (AssociatedGraded (bernsteinFiltration K σ))
        (AssociatedGradedModule init.Γ) = (d : WithBot ℕ∞) ∧
      Nontrivial (DualCohom init (2 * Fintype.card σ - d)) := by
  let P := AssociatedGraded (bernsteinFiltration K σ); let τ := transposeGradedEquiv K σ
  have _ : IsDomain P := isDomain_associatedGradedBernstein K σ
  have _ : Algebra.FiniteType K P := finiteType_associatedGradedBernstein K σ
  have _ : IsNoetherianRing P := isNoetherianRing_associatedGradedBernstein K σ
  have _ : Module.Finite P (AssociatedGradedModule init.Γ) :=
    ((isGoodModuleFiltration_iff (bernsteinFiltration K σ) init.Γ).mp init.goodN).2
  have _ : IsExhaustiveModule init.Γ :=
    ((isGoodModuleFiltration_iff (bernsteinFiltration K σ) init.Γ).mp init.goodN).1
  have _ : Nontrivial (AssociatedGradedModule init.Γ) :=
    nontrivial_associatedGradedModule_of_nontrivial (K := K) (σ := σ) init.Γ
  obtain ⟨d, p, hp_prime, hd_le, hdim, hp_min, hht⟩ :=
    exists_minimalPrime_dim_eq (K := K) P (ringKrullDim_associatedGradedBernstein K σ)
      (AssociatedGradedModule init.Γ)
  let j₀ := 2 * Fintype.card σ - d
  have hj₀_le : j₀ ≤ 2 * Fintype.card σ := Nat.sub_le _ _
  have hht' : p.height = (j₀ : ℕ∞) := hht
  obtain ⟨d₀, w₀, hw₀_nmem, hw₀_ann⟩ := exists_homog_ann_ext_succ init hj₀_le p hht'
  obtain ⟨m₀, ψ₀, hm₀_pos, hψ₀_ker, hψ₀_nt⟩ :=
    exists_homog_nontorsion_ext init hj₀_le p hp_min hht'
  have hex_lt : ∀ {k : ℕ} (hk : k < j₀)
      (x : AssociatedGradedModule (init.dualFilt k)),
      x ∈ LinearMap.ker (grDualDiff init (by omega : k ≤ 2 * Fintype.card σ + 1)) →
      x ∈ grPrevIm init (by omega : k ≤ 2 * Fintype.card σ + 1) := fun {k} hk x hx ↦ by
    refine exact_grDualDiff_of_subsingleton init (by omega) ?_ x hx
    have _ : IsRegularRing P := isRegularRing_associatedGradedBernstein K σ
    exact ext_subsingleton_of_add_supportDim_lt_reg K P (ringKrullDim_associatedGradedBernstein K σ)
      (AssociatedGradedModule init.Γ) _
      (by rw [hdim]; exact_mod_cast (by omega : k + d < 2 * Fintype.card σ))
  refine ⟨d, hd_le, hdim, ?_⟩
  by_cases hd₀ : d₀ = 0
  · subst hd₀
    have hw₀_unit : ∃ c : K, c ≠ 0 ∧ w₀.1 = algebraMap K (WeylAlgebra K σ) c := by
      rcases (Submodule.mem_one (R := K)).mp
        ((bernsteinFiltration_zero (k := K) (σ := σ)).le w₀.2) with ⟨c, hc⟩
      refine ⟨c, fun hc0 ↦ hw₀_nmem ?_, hc.symm⟩
      have hw0 : w₀ = 0 := Subtype.ext (by rw [← hc, hc0, map_zero, ZeroMemClass.coe_zero])
      rw [hw0, map_zero, map_zero]; exact zero_mem _
    obtain ⟨c, hc0, hwc⟩ := hw₀_unit
    have hex_succ : ∀ y ∈ LinearMap.ker (grDualDiff init
        (by omega : j₀ + 1 ≤ 2 * Fintype.card σ + 1)),
        y ∈ LinearMap.range (grDualDiff init (by omega : j₀ ≤ 2 * Fintype.card σ + 1)) := by
      intro y hy; obtain ⟨u, hu⟩ := hw₀_ann y hy
      have hs : symbol (bernsteinFiltration K σ) 0 w₀ = algebraMap K P c := by
        rw [show w₀ = ⟨algebraMap K (WeylAlgebra K σ) c, algebraMap_mem_zero _ c⟩ from
          Subtype.ext hwc, symbol_algebraMap]
      rw [hs, algebraMap_smul] at hu
      refine ⟨c⁻¹ • u, ?_⟩
      rw [LinearMap.map_smul_of_tower, hu, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hdrop : ∀ (q : ℕ) (φ : DualHom K σ (Fin (init.itR j₀) → WeylAlgebra K σ))
        (hφ : φ ∈ init.dualFilt j₀ m₀), q ≤ m₀ - 1 →
        init.dualDiffD j₀ φ ∈ init.dualFilt (j₀ + 1) q →
        ∃ (φ' : DualHom K σ (Fin (init.itR j₀) → WeylAlgebra K σ)) (hφ' : φ' ∈ init.dualFilt j₀ m₀),
          init.dualDiffD j₀ φ' = 0 ∧
          moduleSymbol (init.dualFilt j₀) m₀ ⟨φ', hφ'⟩ =
            moduleSymbol (init.dualFilt j₀) m₀ ⟨φ, hφ⟩ := by
      intro q; induction q with
      | zero =>
        intro φ hφ _ hd0; rw [init.dualFilt_zero_eq_bot (by omega), Submodule.mem_bot] at hd0
        exact ⟨φ, hφ, hd0, rfl⟩
      | succ q ih =>
        intro φ hφ hq hdq
        obtain ⟨y, hy⟩ := hex_succ _ (ker_sym_dualDiff init hj₀_le φ hdq)
        obtain ⟨u, hu, hdu⟩ := dualFilt_drop_deg init hj₀_le φ hdq y hy
        have hφu : φ - u ∈ init.dualFilt j₀ m₀ := sub_mem hφ
          (init.dualFilt_mono j₀ (by omega) hu)
        obtain ⟨φ', hφ', hd0', hsym'⟩ := ih (φ - u) hφu (by omega) hdu
        exact ⟨φ', hφ', hd0', hsym'.trans (sub_deg_moduleSymbol init hm₀_pos hq φ u hφ hu)⟩
    have hprev_eq : modulePrev (init.dualFilt (j₀ + 1)) m₀ =
        init.dualFilt (j₀ + 1) (m₀ - 1) := by
      conv_lhs => rw [show m₀ = (m₀ - 1) + 1 by omega, modulePrev_succ]
    have hψ₀_d : init.dualDiffD j₀ ψ₀.1 ∈ init.dualFilt (j₀ + 1) (m₀ - 1) := by
      rw [grDualDiff, mapAssociatedGradedModule_moduleSymbol, moduleSymbol_eq_zero_iff] at hψ₀_ker
      rw [hprev_eq] at hψ₀_ker
      exact hψ₀_ker
    obtain ⟨φ', hφ', hd0', hsym'⟩ := hdrop (m₀ - 1) ψ₀.1 ψ₀.2 le_rfl hψ₀_d
    exact nontrivial_dualCohom_of_not_prev init j₀ hj₀_le (fun hk x hx ↦ hex_lt hk x hx) m₀ φ' hφ'
      (LinearMap.mem_ker.mpr hd0') (by
        rw [hsym']; simpa using hψ₀_nt 1 (by
          rw [map_one]
          exact fun h1 ↦ hp_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)))
  · have hd₀_pos : 1 ≤ d₀ := Nat.one_le_iff_ne_zero.mpr hd₀
    let U := subspaceFiltration (init.dualFilt (j₀ + 1)) (LinearMap.range (init.dualDiffD j₀))
    let V := pushforwardModuleFiltration (init.dualFilt j₀) (init.dualDiffD j₀).rangeRestrict
    obtain ⟨c, hc⟩ := (areBoundedlyEquivalent_iff U V).mp
      (areBoundedlyEquivalent_of_isGoodModuleFiltration
        (isGoodModuleFiltration_subspace (init.isGoodModuleFiltration_dualFilt (j₀ + 1)) _)
        (isGoodModuleFiltration_pushforward_of_surjective (init.isGoodModuleFiltration_dualFilt j₀)
          (LinearMap.surjective_rangeRestrict _)))
    obtain ⟨φc, hφc, hdc, hsymc⟩ :=
      dualFilt_step_r init hj₀_le hm₀_pos hd₀_pos w₀ ψ₀ hψ₀_ker hw₀_ann c
    let N := m₀ + c * d₀
    have hN_ge : c + 1 ≤ N := by dsimp only [N]; nlinarith
    have hc_mem : (⟨init.dualDiffD j₀ φc, LinearMap.mem_range.mpr ⟨φc, rfl⟩⟩ :
        LinearMap.range (init.dualDiffD j₀)) ∈ U (N - (c + 1)) := by
      dsimp only [U]; rw [subspaceFiltration_def, Submodule.mem_comap]; exact hdc
    have hv_mem := (hc (N - (c + 1))).1 hc_mem
    dsimp only [V] at hv_mem
    rw [pushforwardModuleFiltration_def, Submodule.mem_map] at hv_mem
    obtain ⟨η, hη, hη_eq⟩ := hv_mem
    have hη_eq' : init.dualDiffD j₀ η = init.dualDiffD j₀ φc := congrArg Subtype.val hη_eq
    have hη_le : N - (c + 1) + c ≤ N - 1 := by omega
    have hφ_mem : φc - η ∈ init.dualFilt j₀ N :=
      sub_mem hφc (init.dualFilt_mono j₀ (hη_le.trans (Nat.sub_le _ _)) hη)
    refine nontrivial_dualCohom_of_not_prev init j₀ hj₀_le (fun hk x hx ↦ hex_lt hk x hx) N
      (φc - η) hφ_mem (LinearMap.mem_ker.mpr (by rw [map_sub, hη_eq', sub_self])) ?_
    rw [sub_deg_moduleSymbol init (by omega) hη_le φc η hφc hη, hsymc]
    exact hψ₀_nt ((symbol (bernsteinFiltration K σ) d₀ w₀) ^ c) (by
      rw [map_pow]; exact p.primeCompl.pow_mem hw₀_nmem c)

end SharpNonvanishing

end PaperLib.WeylAlgebra
