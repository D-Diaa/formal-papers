/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.VanishingCycles.IgusaLubinTate.WeightMonodromyPurity
public import PaperLib.AlgebraicGeometry.VanishingCycles.IgusaLubinTate.WeilDeligneMonodromy
public import PaperLib.RepresentationTheory.Langlands.LFactor
public import PaperLib.RepresentationTheory.Langlands.WeilDeligne

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Ring

/-!
# Classification and Local L-Factors of Weight-Monodromy Pure Weil–Deligne Representations

This module constructs Frobenius-homogeneous Jordan-chain bases and classifies finite-dimensional
Frobenius-semisimple Weil–Deligne representations $(\rho, N)$ of $\mathbb{Z}$ satisfying Frobenius
weight-monodromy purity for a non-torsion scale parameter $q_{1/2} \in k^\times$, determining their
Jordan partitions, monodromy power ranks, Weil–Deligne isomorphism classes, and inverse local
$L$-factors, both in a single $\alpha q_{1/2}^{\mathbb{Z}}$-orbit and across finite multi-orbit
direct-sum decompositions.

Note: Following the sibling modules in
`PaperLib/AlgebraicGeometry/VanishingCycles/IgusaLubinTate/`, public declarations in this module
are placed in `namespace PaperLib.AlgebraicGeometry.IgusaLubinTate`.

## Main results

* `exists_homogeneous_jordanChainBasis`: existence of a Jordan-chain basis for $N$ whose chain
  heads are Frobenius eigenvectors in a single $\alpha q_{1/2}^{\mathbb{Z}}$-orbit.
* `weilDeligne_classification_of_isWeightMonodromyPure`: classification and inverse local
  $L$-factor determination for weight-monodromy pure representations in a single
  $\alpha q_{1/2}^{\mathbb{Z}}$-orbit against a centered segment family.
* `weilDeligne_multiOrbit_classification`: extension to finite direct-sum decompositions over
  pairwise disjoint $\alpha_c q_{1/2}^{\mathbb{Z}}$-orbits.
* `localCompatibility_steinberg_unconditional`: automatic weight-monodromy purity,
  $\mathrm{Sp}^{\circ}_{q_{1/2}, \alpha}(n)$ isomorphism, and inverse local $L$-factor for
  $n$-dimensional Steinberg representations with $N^{n - 1} \neq 0$.
* `localCompatibility_unramified_unconditional`: monodromy vanishing ($N = 0$), trivial-monodromy
  decomposition, and inverse local $L$-factor $(1 - \alpha X)^n$ when
  $\rho(\Phi) = \alpha \cdot 1$ and $q_{1/2}^2 \neq 1$.

## References

* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), 2311–2413.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies **151**, Princeton University Press, 2001.
-/

public section

namespace PaperLib.AlgebraicGeometry.IgusaLubinTate

open Module (End)
open Polynomial
open scoped BigOperators DirectSum

/-! ### Homogeneous Jordan-Chain Bases and Single-Orbit Classification -/

section LocalCompatibilityMain

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private lemma iSupIndep_weightEigenspace {q_half : kˣ} (hq : ¬ IsOfFinOrder q_half) (α : kˣ)
    (Φ : End k V) :
    iSupIndep fun j : ℤ ↦ End.eigenspace Φ (weightEigenvalue q_half α j) := by
  have hgen := (End.independent_genEigenspace Φ 1).comp (weightEigenvalue_injective hq α)
  convert hgen using 1; ext j; simp only [Function.comp_apply, End.eigenspace_def]

private lemma toDS_of_mem {E : ℤ → Submodule k V} (hInt : DirectSum.IsInternal E)
    (t : ℤ) {z : V} (hz : z ∈ E t) :
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).symm z =
      DirectSum.of (fun s ↦ E s) t ⟨z, hz⟩ :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).injective <| by
    rw [LinearEquiv.apply_symm_apply]
    change z = DirectSum.coeLinearMap E (DirectSum.of (fun s ↦ E s) t ⟨z, hz⟩)
    rw [DirectSum.coeLinearMap_of]

private lemma eq_sum_toDS [DecidableEq V] {E : ℤ → Submodule k V}
    (hInt : DirectSum.IsInternal E) (u : V) :
    let toDS := (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).symm
    u = ∑ t ∈ (toDS u).support, ((toDS u t : E t) : V) := by
  intro toDS
  have h1 : DirectSum.coeLinearMap E (toDS u) = u := toDS.symm_apply_apply u
  conv_lhs => rw [← h1]
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]

private lemma graded_pow_component {E : ℤ → Submodule k V} (hInt : DirectSum.IsInternal E)
    {N : End k V} (hshift : ∀ (j : ℤ) (v : V), v ∈ E j → N v ∈ E (j - 2)) (r : ℕ) (u : V)
    (j : ℤ) :
    (((LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).symm ((N ^ r) u) j : E j) : V) =
      (N ^ r) (((LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).symm u
        (j + 2 * (r : ℤ)) : E (j + 2 * (r : ℤ))) : V) := by
  classical
  let toDS := (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).symm
  change ((toDS ((N ^ r) u) j : E j) : V) =
    (N ^ r) ((toDS u (j + 2 * (r : ℤ)) : E (j + 2 * (r : ℤ))) : V)
  have hpow_shift : ∀ (t : ℤ) (v : V), v ∈ E t → (N ^ r) v ∈ E (t - 2 * (r : ℤ)) := by
    induction r with
    | zero => intro _ _ hv; simpa using hv
    | succ r ih =>
      intro t v hv; rw [pow_succ', mul_apply_eq_comp]
      have h1 := hshift (t - 2 * (r : ℤ)) ((N ^ r) v) (ih t v hv)
      have hexp : t - 2 * ((r : ℤ) + 1) = t - 2 * (r : ℤ) - 2 := by ring
      simpa [Nat.cast_add, Nat.cast_one, hexp] using h1
  have hu_eq : u = ∑ t ∈ (toDS u).support, ((toDS u t : E t) : V) := eq_sum_toDS hInt u
  have hNy : toDS ((N ^ r) u) = ∑ t ∈ (toDS u).support,
      DirectSum.of (fun s ↦ E s) (t - 2 * (r : ℤ))
        ⟨(N ^ r) ((toDS u t : E t) : V), hpow_shift t _ (toDS u t).2⟩ := by
    conv_lhs => rw [hu_eq]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ toDS_of_mem hInt _ (hpow_shift t _ (toDS u t).2)
  have hcomp := congrArg (fun f : ⨁ s : ℤ, E s ↦ (f j : V)) hNy
  rw [DFinsupp.finsetSum_apply, Submodule.coe_sum] at hcomp
  by_cases hmem : j + 2 * (r : ℤ) ∈ (toDS u).support
  · rw [Finset.sum_eq_single (j + 2 * (r : ℤ))] at hcomp
    · have heq : ∀ (t : ℤ) (_ht : t = j) (v : E t),
          (DirectSum.of (fun s ↦ E s) t v j : V) = (v : V) := by
        rintro t rfl v; simp [DirectSum.of_eq_same]
      rw [heq _ (by omega)] at hcomp
      exact hcomp
    · intro t _ ht; simp [DirectSum.of_eq_of_ne _ _ _ (show j ≠ t - 2 * (r : ℤ) by omega)]
    · intro habs; exact False.elim (habs hmem)
  · have hzero : (toDS u (j + 2 * (r : ℤ)) : V) = 0 := by
      have hz := DFinsupp.notMem_support_iff.mp hmem; simp [hz]
    rw [Finset.sum_eq_zero] at hcomp
    · rw [hzero, map_zero]; exact hcomp
    · intro t ht
      have hne : j ≠ t - 2 * (r : ℤ) := fun hc ↦ hmem ((show t = j + 2 * (r : ℤ) by omega) ▸ ht)
      simp [DirectSum.of_eq_of_ne _ _ _ hne]

private lemma exists_sub_complement {P Q : Submodule k V} (hPQ : Q ≤ P) :
    ∃ C : Submodule k V, C ≤ P ∧ C ⊓ Q = ⊥ ∧ C ⊔ Q = P := by
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl (Q.comap P.subtype)
  refine ⟨R.map P.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]; rintro v ⟨⟨⟨u, huP⟩, huR, hu_eq⟩, hvQ⟩
    change u = v at hu_eq; subst hu_eq
    have hu : (⟨u, huP⟩ : P) ∈ Q.comap P.subtype ⊓ R := ⟨hvQ, huR⟩
    rw [hR.inf_eq_bot] at hu; exact congrArg Subtype.val hu
  · refine le_antisymm (sup_le (Submodule.map_subtype_le _ _) hPQ) fun v hv ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp
      (hR.sup_eq_top ▸ Submodule.mem_top : (⟨v, hv⟩ : P) ∈ Q.comap P.subtype ⊔ R)
    rw [← show (b : V) + (a : V) = v by rw [add_comm]; exact congrArg Subtype.val hab]
    exact Submodule.add_mem_sup ⟨b, hb, rfl⟩ ha

private lemma graded_tails_linearIndependent {E : ℤ → Submodule k V} (hInt : DirectSum.IsInternal E)
    {K C : ℤ → ℕ → Submodule k V} (hK_le : ∀ j r₁ r₂, r₁ ≤ r₂ → K j r₂ ≤ K j r₁)
    (hK_E : ∀ j r, K j r ≤ E j) (hC_le : ∀ j r, C j r ≤ K j r)
    (hC_inf : ∀ j r, C j r ⊓ K j (r + 1) = ⊥) (Wfin : Finset ℤ) (d : ℕ)
    (bC : ∀ j r, Module.Basis (Fin (Module.finrank k (C j r))) k (C j r)) :
    LinearIndependent k
      (fun a : Σ p : Wfin × Fin d, Fin (Module.finrank k (C p.1.1 p.2.1)) ↦
        (bC a.1.1.1 a.1.2.1 a.2 : V)) := by
  classical
  let toDS := (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).symm
  rw [Fintype.linearIndependent_iff]; intro g hg ⟨⟨j, r⟩, m⟩
  have hj_sum : ∑ r' : Fin d, ∑ m' : Fin (Module.finrank k (C j.1 r'.1)),
      g ⟨⟨j, r'⟩, m'⟩ • (bC j.1 r'.1 m' : V) = 0 := by
    have hcomp := congrArg (fun f : ⨁ s : ℤ, E s ↦ (f j.1 : V)) (congrArg toDS hg)
    rw [map_zero, DFinsupp.zero_apply, ZeroMemClass.coe_zero, map_sum,
      DFinsupp.finsetSum_apply, Submodule.coe_sum] at hcomp
    rw [← hcomp, Fintype.sum_sigma, Fintype.sum_prod_type]; symm
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [map_smul, toDS_of_mem hInt j.1 (hK_E _ _ (hC_le _ _ (bC j.1 r'.1 m').2)),
        DFinsupp.smul_apply, DirectSum.of_eq_same, Submodule.coe_smul]
    · intro j' _ hne; refine Finset.sum_eq_zero fun r' _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
      rw [map_smul, toDS_of_mem hInt j'.1 (hK_E _ _ (hC_le _ _ (bC j'.1 r'.1 m').2)),
        DFinsupp.smul_apply, DirectSum.of_eq_of_ne _ _ _ (fun h ↦ hne (Subtype.ext h.symm)),
        smul_zero, ZeroMemClass.coe_zero]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hvan : ∀ n : ℕ, ∀ (r' : Fin d), (r' : ℕ) < n → ∀ m', g ⟨⟨j, r'⟩, m'⟩ = 0 := by
    intro n; induction n with
    | zero => intro _ hr'; omega
    | succ n ih =>
      intro r' hr'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr') with hlt | heq
      · exact ih r' hlt
      · set x := ∑ m', g ⟨⟨j, r'⟩, m'⟩ • (bC j.1 r'.1 m' : V)
        set y := ∑ s ∈ Finset.univ.filter (fun s : Fin d ↦ (r' : ℕ) < (s : ℕ)),
          ∑ m', g ⟨⟨j, s⟩, m'⟩ • (bC j.1 s.1 m' : V)
        have hxy : x + y = 0 := by
          rw [← hj_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun s : Fin d ↦ (r' : ℕ) < (s : ℕ)), add_comm]; congr 1
          rw [Finset.sum_eq_single r']
          · intro s hs hne
            have hne' : (s : ℕ) ≠ (r' : ℕ) := fun hc ↦ hne (Fin.ext hc)
            have := (Finset.mem_filter.mp hs).2
            exact Finset.sum_eq_zero fun m' _ ↦ by rw [ih s (by omega) m', zero_smul]
          · intro habs
            exact False.elim (habs (Finset.mem_filter.mpr ⟨Finset.mem_univ r', by omega⟩))
        have hxC : x ∈ C j.1 r'.1 := Submodule.sum_mem _ fun m' _ ↦
          Submodule.smul_mem _ _ (bC j.1 r'.1 m').2
        have hyK : y ∈ K j.1 (r'.1 + 1) := Submodule.sum_mem _ fun s hs ↦
          Submodule.sum_mem _ fun m' _ ↦ Submodule.smul_mem _ _ <|
            hK_le j.1 (r'.1 + 1) s.1 (by have := (Finset.mem_filter.mp hs).2; omega)
              (hC_le _ _ (bC j.1 s.1 m').2)
        have hx0 : x = 0 := by
          have hmem : x ∈ C j.1 r'.1 ⊓ K j.1 (r'.1 + 1) :=
            ⟨hxC, (eq_neg_of_add_eq_zero_left hxy) ▸ Submodule.neg_mem _ hyK⟩
          rwa [hC_inf] at hmem
        exact Fintype.linearIndependent_iff.mp (bC j.1 r'.1).linearIndependent
          (fun m' ↦ g ⟨⟨j, r'⟩, m'⟩) (Subtype.ext (by simpa [x, Submodule.coe_sum] using hx0))
  exact hvan d r r.2 m

private lemma chains_linearIndependent_of_tails {ι : Type*} [Finite ι] {N : End k V}
    {len : ι → ℕ} {head tail : ι → V} (hlen : ∀ a, 1 ≤ len a)
    (htail_eq : ∀ a, (N ^ (len a - 1)) (head a) = tail a)
    (hpow_len : ∀ a, (N ^ len a) (head a) = 0) (htail_li : LinearIndependent k tail) :
    LinearIndependent k (fun p : Σ a : ι, Fin (len a) ↦ (N ^ (p.2 : ℕ)) (head p.1)) := by
  classical
  let _ := Fintype.ofFinite ι
  have hpow_ge : ∀ (a : ι) (s : ℕ), len a ≤ s → (N ^ s) (head a) = 0 := fun a s hs ↦ by
    rw [show s = (s - len a) + len a by omega, pow_add, mul_apply_eq_comp, hpow_len a, map_zero]
  rw [Fintype.linearIndependent_iff]; intro g hg; by_contra hne; push Not at hne
  let S : Finset (Σ a : ι, Fin (len a)) := Finset.univ.filter fun p ↦ g p ≠ 0
  obtain ⟨p₀, hp₀S, hp₀_max⟩ := S.exists_max_image (fun p ↦ len p.1 - 1 - (p.2 : ℕ))
    (by obtain ⟨p, hp⟩ := hne; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
  set M := len p₀.1 - 1 - (p₀.2 : ℕ)
  have hNM := congrArg (N ^ M) hg; rw [map_zero, map_sum] at hNM
  have hterm : ∀ p : Σ a : ι, Fin (len a),
      (N ^ M) (g p • (N ^ (p.2 : ℕ)) (head p.1)) =
        if (p.2 : ℕ) + M = len p.1 - 1 then g p • tail p.1 else 0 := fun p ↦ by
    by_cases hgp : g p = 0
    · simp [hgp]
    · have hle : len p.1 - 1 - (p.2 : ℕ) ≤ M :=
        hp₀_max p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hgp⟩)
      rw [map_smul, ← mul_apply_eq_comp, ← pow_add]
      by_cases heq : (p.2 : ℕ) + M = len p.1 - 1
      · simp only [heq, ↓reduceIte]; rw [show M + (p.2 : ℕ) = len p.1 - 1 by omega, htail_eq]
      · simp only [heq, ↓reduceIte]
        have := hlen p.1; rw [hpow_ge p.1 (M + (p.2 : ℕ)) (by omega), smul_zero]
  have hsum_eq : ∑ a : ι,
      (if h : M < len a then g ⟨a, ⟨len a - 1 - M, by omega⟩⟩ else 0) • tail a = 0 := by
    rw [← hNM, Fintype.sum_sigma
      (fun p : Σ a : ι, Fin (len a) ↦ (N ^ M) (g p • (N ^ (p.2 : ℕ)) (head p.1)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; simp_rw [hterm]
    by_cases hMa : M < len a
    · simp only [hMa, ↓reduceDIte]; symm
      rw [Finset.sum_eq_single (⟨len a - 1 - M, by omega⟩ : Fin (len a))]
      · simp [show len a - 1 - M + M = len a - 1 by omega]
      · intro s _ hs
        simp [show (s : ℕ) + M ≠ len a - 1 from
          fun hc ↦ hs (Fin.ext (by change (s : ℕ) = len a - 1 - M; omega))]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    · simp only [hMa, ↓reduceDIte, zero_smul]; symm
      exact Finset.sum_eq_zero fun s _ ↦ by simp [show (s : ℕ) + M ≠ len a - 1 by omega]
  have hzero := Fintype.linearIndependent_iff.mp htail_li _ hsum_eq p₀.1
  have hMp₀ : M < len p₀.1 := by have := hlen p₀.1; omega
  simp only [hMp₀, ↓reduceDIte] at hzero
  have hp₀_eq : (⟨p₀.1, ⟨len p₀.1 - 1 - M, by omega⟩⟩ : Σ a : ι, Fin (len a)) = p₀ := by
    rcases p₀ with ⟨a₀, s₀⟩; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only [M]; omega)))
  rw [hp₀_eq] at hzero; exact (Finset.mem_filter.mp hp₀S).2 hzero

/-- **Existence of Homogeneous Jordan-Chain Basis.** Any finite-dimensional Frobenius-semisimple
Weil–Deligne representation $(\rho, N)$ with eigenvalues in $\{\alpha q_{1/2}^j\}$ and non-torsion
$q_{1/2}$ admits a Jordan-chain basis whose chain heads are Frobenius eigenvectors. -/
theorem exists_homogeneous_jordanChainBasis [FiniteDimensional k V] {q_half α : kˣ}
    (hq : ¬ IsOfFinOrder q_half) {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hWD : ρ.IsWeilDeligne (specialScaleChar (q_half ^ 2)) N)
    (hss : ⨆ j : ℤ,
      End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j) = ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (c : N.JordanChainBasis ι) (topWt : ι → ℤ),
      ∀ a : ι,
        c.head a ∈ End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
          (weightEigenvalue q_half α (topWt a)) := by
  classical
  let E : ℤ → Submodule k V := fun j ↦
    End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)
  have hInt : DirectSum.IsInternal E :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top E).mpr
      ⟨iSupIndep_weightEigenspace hq α _, hss⟩
  have hshift : ∀ (j : ℤ) (v : V), v ∈ E j → N v ∈ E (j - 2) := fun j _ hv ↦
    mapsTo_weightEigenspace_of_isMonodromy hWD.isMonodromy j hv
  let toDS := (LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt).symm
  let bV := Module.finBasis k V
  let Wfin : Finset ℤ := Finset.univ.biUnion fun t ↦ (toDS (bV t)).support
  have hWfin : ∀ j : ℤ, j ∉ Wfin → E j = ⊥ := fun j hj ↦ by
    rw [Submodule.eq_bot_iff]; intro v hv
    have hcomp := congrArg (fun f : ⨁ s : ℤ, E s ↦ (f j : V))
      (congrArg toDS (bV.sum_repr v).symm)
    rw [toDS_of_mem hInt j hv, DirectSum.of_eq_same, map_sum,
      DFinsupp.finsetSum_apply, Submodule.coe_sum] at hcomp
    change v = ∑ t, (toDS (bV.repr v t • bV t) j : V) at hcomp
    rw [hcomp]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [map_smul, DFinsupp.smul_apply, Submodule.coe_smul,
      DFinsupp.notMem_support_iff.mp (fun hm ↦ hj (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        hm⟩)), ZeroMemClass.coe_zero, smul_zero]
  obtain ⟨d, hd⟩ := hWD.isNilpotent
  let K : ℤ → ℕ → Submodule k V := fun j r ↦ E j ⊓ LinearMap.ker N ⊓ LinearMap.range (N ^ r)
  have hK_anti : ∀ j r, K j (r + 1) ≤ K j r := fun j r v hv ↦
    ⟨hv.1, by obtain ⟨u, hu⟩ := hv.2; exact ⟨N u, by rw [← hu, pow_succ, mul_apply_eq_comp]⟩⟩
  have hK_le : ∀ j r₁ r₂, r₁ ≤ r₂ → K j r₂ ≤ K j r₁ := fun j r₁ r₂ hle ↦ by
    induction hle with | refl => exact le_rfl | step _ ih => exact (hK_anti j _).trans ih
  have hK_d : ∀ j, K j d = ⊥ := fun j ↦ by
    rw [Submodule.eq_bot_iff]; intro v hv
    obtain ⟨u, hu⟩ := hv.2; rw [hd, LinearMap.zero_apply] at hu; exact hu.symm
  choose C hC_le hC_inf hC_sup using fun j r ↦ exists_sub_complement (hK_anti j r)
  let bC := fun j r ↦ Module.finBasis k (C j r)
  let ι : Type := Σ p : Wfin × Fin d, Fin (Module.finrank k (C p.1.1 p.2.1))
  let tail : ι → V := fun a ↦ (bC a.1.1.1 a.1.2.1 a.2 : V)
  have htail_K : ∀ a : ι, tail a ∈ K a.1.1.1 a.1.2.1 := fun a ↦ hC_le _ _ (bC _ _ a.2).2
  have hex_head : ∀ a : ι,
      ∃ v : V, v ∈ E (a.1.1.1 + 2 * (a.1.2.1 : ℤ)) ∧ (N ^ (a.1.2.1 : ℕ)) v = tail a := fun a ↦ by
    obtain ⟨u, hu⟩ := (htail_K a).2
    refine ⟨((toDS u (a.1.1.1 + 2 * (a.1.2.1 : ℤ)) : E _) : V), (toDS u _).2, ?_⟩
    have hcomp := graded_pow_component hInt hshift a.1.2.1 u a.1.1.1
    rw [hu, toDS_of_mem hInt a.1.1.1 (htail_K a).1.1, DirectSum.of_eq_same] at hcomp
    exact hcomp.symm
  choose head hhead_mem hhead_pow using hex_head
  let len : ι → ℕ := fun a ↦ a.1.2.1 + 1
  have hpow_len : ∀ a : ι, (N ^ len a) (head a) = 0 := fun a ↦ by
    change (N ^ (a.1.2.1 + 1)) (head a) = 0
    rw [pow_succ', mul_apply_eq_comp, hhead_pow a]; exact LinearMap.mem_ker.mp (htail_K a).1.2
  let c : N.JordanChainBasis ι :=
    { len := len, head := head, len_pos := fun _ ↦ Nat.succ_pos _, pow_len_apply_head := hpow_len
      span_eq_top := by
        set S := Submodule.span k (Set.range fun p : Σ a : ι, Fin (len a) ↦
          (N ^ (p.2 : ℕ)) (head p.1))
        have hS_inv : ∀ x ∈ S, N x ∈ S := fun x hx ↦ by
          refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
            (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact S.add_mem ha hb)
            (fun _ _ _ ha ↦ by rw [map_smul]; exact S.smul_mem _ ha) hx
          obtain ⟨⟨a, s⟩, rfl⟩ := hy; rw [← mul_apply_eq_comp, ← pow_succ']
          by_cases hlt : (s : ℕ) + 1 < len a
          · exact Submodule.subset_span ⟨⟨a, ⟨(s : ℕ) + 1, hlt⟩⟩, rfl⟩
          · rw [show (s : ℕ) + 1 = len a by omega, hpow_len a]; exact S.zero_mem
        have hK_span : ∀ (j : ℤ) (r : ℕ) (v : V), v ∈ K j r → ∃ u ∈ S, (N ^ r) u = v := by
          intro j r
          have haux : ∀ m r : ℕ, d - r = m → ∀ v ∈ K j r, ∃ u ∈ S, (N ^ r) u = v := by
            intro m; induction m with
            | zero =>
              intro r hm v hv
              have hv0 : v = 0 := by have := hK_le j d r (by omega) hv; rwa [hK_d j] at this
              exact ⟨0, S.zero_mem, by rw [map_zero, hv0]⟩
            | succ m ih =>
              intro r hm v hv; have hrd : r < d := by omega
              by_cases hjW : j ∈ Wfin
              · rw [← hC_sup j r] at hv
                obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
                obtain ⟨u₂, hu₂S, hu₂eq⟩ := ih (r + 1) (by omega) v₂ hv₂
                have hv₁_exp : v₁ = ∑ t, (bC j r).repr ⟨v₁, hv₁⟩ t •
                    tail ⟨⟨⟨j, hjW⟩, ⟨r, hrd⟩⟩, t⟩ := by
                  have h1 := congrArg Subtype.val ((bC j r).sum_repr ⟨v₁, hv₁⟩).symm
                  simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
                let u₁ : V := ∑ t, (bC j r).repr ⟨v₁, hv₁⟩ t • head ⟨⟨⟨j, hjW⟩, ⟨r, hrd⟩⟩, t⟩
                have hu₁S : u₁ ∈ S := Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ <|
                  Submodule.subset_span ⟨⟨⟨⟨⟨j, hjW⟩, ⟨r, hrd⟩⟩, t⟩, ⟨0, Nat.succ_pos _⟩⟩, by simp⟩
                have hu₁eq : (N ^ r) u₁ = v₁ :=
                  calc (N ^ r) u₁
                      = ∑ t, (bC j r).repr ⟨v₁, hv₁⟩ t •
                          (N ^ r) (head ⟨⟨⟨j, hjW⟩, ⟨r, hrd⟩⟩, t⟩) := by
                        rw [map_sum]; exact Finset.sum_congr rfl fun t _ ↦ map_smul _ _ _
                    _ = ∑ t, (bC j r).repr ⟨v₁, hv₁⟩ t • tail ⟨⟨⟨j, hjW⟩, ⟨r, hrd⟩⟩, t⟩ :=
                        Finset.sum_congr rfl fun t _ ↦ by
                          rw [hhead_pow ⟨⟨⟨j, hjW⟩, ⟨r, hrd⟩⟩, t⟩]
                    _ = v₁ := hv₁_exp.symm
                refine ⟨u₁ + N u₂, S.add_mem hu₁S (hS_inv u₂ hu₂S), ?_⟩
                rw [map_add, hu₁eq, ← mul_apply_eq_comp, ← pow_succ, hu₂eq]
              · have hv0 : v = 0 := by have := hv.1.1; rwa [hWfin j hjW] at this
                exact ⟨0, S.zero_mem, by rw [map_zero, hv0]⟩
          exact haux (d - r) r rfl
        have hker_le : ∀ t : ℕ, LinearMap.ker (N ^ t) ≤ S := by
          intro t; induction t with
          | zero =>
            intro x hx; rw [LinearMap.mem_ker, pow_zero, one_apply_eq_self] at hx
            rw [hx]; exact S.zero_mem
          | succ t ih =>
            intro x hx; set y := (N ^ t) x
            have hyN : N y = 0 := by
              rw [← mul_apply_eq_comp, ← pow_succ']; exact LinearMap.mem_ker.mp hx
            have hy_eq : y = ∑ j ∈ (toDS y).support, ((toDS y j : E j) : V) := eq_sum_toDS hInt y
            have hex_u : ∀ j, j ∈ (toDS y).support → ∃ u ∈ S, (N ^ t) u = ((toDS y j : E j) : V) :=
              fun j _ ↦ by
                have hNcomp : N ((toDS y j : E j) : V) = 0 := by
                  have h1 := graded_pow_component hInt hshift 1 y (j - 2)
                  simp only [pow_one, hyN, map_zero, DFinsupp.zero_apply,
                    ZeroMemClass.coe_zero] at h1
                  have hj : j - 2 + 2 * ((1 : ℕ) : ℤ) = j := by omega
                  rw [hj] at h1
                  exact h1.symm
                have hRcomp : ((toDS y j : E j) : V) ∈ LinearMap.range (N ^ t) :=
                  ⟨((toDS x (j + 2 * (t : ℤ)) : E _) : V),
                    (graded_pow_component hInt hshift t x j).symm⟩
                exact hK_span j t _ ⟨⟨(toDS y j).2, hNcomp⟩, hRcomp⟩
            choose u huS hueq using hex_u
            let U : V := ∑ j ∈ (toDS y).support.attach, u j.1 j.2
            have hNU : (N ^ t) U = y :=
              calc (N ^ t) U
                  = ∑ j ∈ (toDS y).support.attach, (N ^ t) (u j.1 j.2) := map_sum _ _ _
                _ = ∑ j ∈ (toDS y).support.attach, ((toDS y j.1 : E j.1) : V) :=
                    Finset.sum_congr rfl fun j _ ↦ hueq j.1 j.2
                _ = ∑ j ∈ (toDS y).support, ((toDS y j : E j) : V) :=
                    Finset.sum_attach (toDS y).support (fun j ↦ ((toDS y j : E j) : V))
                _ = y := hy_eq.symm
            have hsub_ker : x - U ∈ LinearMap.ker (N ^ t) := by
              rw [LinearMap.mem_ker, map_sub, hNU, sub_self]
            have hU_mem : U ∈ S :=
              Submodule.sum_mem S (t := (toDS y).support.attach) fun j _ ↦ huS j.1 j.2
            have hmem : (x - U) + U ∈ S := S.add_mem (ih hsub_ker) hU_mem
            rwa [sub_add_cancel] at hmem
        rw [eq_top_iff]; intro x _
        exact hker_le d (by rw [LinearMap.mem_ker, hd, LinearMap.zero_apply])
      linearIndependent := chains_linearIndependent_of_tails (fun _ ↦ Nat.succ_pos _) hhead_pow
        hpow_len (graded_tails_linearIndependent hInt hK_le (fun _ _ _ hv ↦ hv.1.1) hC_le hC_inf
          Wfin d bC) }
  exact ⟨ι, inferInstance, c, fun a ↦ a.1.1.1 + 2 * (a.1.2.1 : ℤ), hhead_mem⟩

private lemma topWt_eq_len_sub_one_finset {ι : Type*} (len : ι → ℕ) (topWt : ι → ℤ) (s : Finset ι)
    (hlen : ∀ a ∈ s, 1 ≤ len a)
    (heq : ∀ j : ℤ,
      ∑ a ∈ s, (Finset.univ.filter fun i : Fin (len a) ↦ topWt a - 2 * ((i : ℕ) : ℤ) = j).card =
      ∑ a ∈ s, (Finset.univ.filter fun i : Fin (len a) ↦
        (len a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = j).card) :
    ∀ a ∈ s, topWt a = (len a : ℤ) - 1 := by
  classical
  have haux : ∀ n : ℕ, ∀ s : Finset ι, s.card = n → (∀ a ∈ s, 1 ≤ len a) →
      (∀ j : ℤ,
        ∑ a ∈ s, (Finset.univ.filter fun i : Fin (len a) ↦ topWt a - 2 * ((i : ℕ) : ℤ) = j).card =
        ∑ a ∈ s, (Finset.univ.filter fun i : Fin (len a) ↦
          (len a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = j).card) →
      ∀ a ∈ s, topWt a = (len a : ℤ) - 1 := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hcard hlen' heq'
      rcases s.eq_empty_or_nonempty with rfl | hne
      · intro _ ha; simp at ha
      · set Lmax : ℕ := s.sup len
        obtain ⟨a₀, ha₀, ha₀_eq⟩ := Finset.exists_mem_eq_sup s hne len
        have hle_max : ∀ b ∈ s, len b ≤ Lmax := fun _ hb ↦ Finset.le_sup hb
        have htop_le : ∀ a ∈ s, topWt a ≤ (Lmax : ℤ) - 1 := fun a ha ↦ by
          by_contra hgt; push Not at hgt
          have h1 : 0 < (Finset.univ.filter fun i : Fin (len a) ↦
              topWt a - 2 * ((i : ℕ) : ℤ) = topWt a).card :=
            Finset.card_pos.mpr ⟨⟨0, hlen' a ha⟩, by simp⟩
          have hpos : 0 < ∑ b ∈ s, (Finset.univ.filter fun i : Fin (len b) ↦
              topWt b - 2 * ((i : ℕ) : ℤ) = topWt a).card :=
            lt_of_lt_of_le h1 (Finset.single_le_sum
              (f := fun b ↦ (Finset.univ.filter fun i : Fin (len b) ↦
                topWt b - 2 * ((i : ℕ) : ℤ) = topWt a).card) (fun _ _ ↦ Nat.zero_le _) ha)
          rw [heq' (topWt a)] at hpos
          have hzero : ∑ b ∈ s, (Finset.univ.filter fun i : Fin (len b) ↦
              (len b : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = topWt a).card = 0 :=
            Finset.sum_eq_zero fun b hb ↦ Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr
              fun i _ ↦ by have := hle_max b hb; omega
          omega
        have hbot_ge : ∀ a ∈ s, -((Lmax : ℤ) - 1) ≤ topWt a - 2 * ((len a : ℤ) - 1) :=
          fun a ha ↦ by
            by_contra hlt; push Not at hlt; set j₀ : ℤ := topWt a - 2 * ((len a : ℤ) - 1)
            have h1 : 0 < (Finset.univ.filter fun i : Fin (len a) ↦
                topWt a - 2 * ((i : ℕ) : ℤ) = j₀).card :=
              Finset.card_pos.mpr ⟨⟨len a - 1, by have := hlen' a ha; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have := hlen' a ha; dsimp only [j₀]; omega⟩⟩
            have hpos : 0 < ∑ b ∈ s, (Finset.univ.filter fun i : Fin (len b) ↦
                topWt b - 2 * ((i : ℕ) : ℤ) = j₀).card :=
              lt_of_lt_of_le h1 (Finset.single_le_sum
                (f := fun b ↦ (Finset.univ.filter fun i : Fin (len b) ↦
                  topWt b - 2 * ((i : ℕ) : ℤ) = j₀).card) (fun _ _ ↦ Nat.zero_le _) ha)
            rw [heq' j₀] at hpos
            have hzero : ∑ b ∈ s, (Finset.univ.filter fun i : Fin (len b) ↦
                (len b : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = j₀).card = 0 :=
              Finset.sum_eq_zero fun b hb ↦ Finset.card_eq_zero.mpr <|
                Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
                  have := hle_max b hb; have := i.2; omega
            omega
        have hmax_eq : ∀ a ∈ s, len a = Lmax → topWt a = (len a : ℤ) - 1 := fun a ha hl ↦ by
          have := htop_le a ha; have := hbot_ge a ha; omega
        let sRest := s.filter fun a ↦ len a ≠ Lmax
        have hsRest_lt : sRest.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun hEq ↦ ?_⟩)
          have ha₀_rest : a₀ ∈ sRest := hEq.symm ▸ ha₀
          exact (Finset.mem_filter.mp ha₀_rest).2 ha₀_eq.symm
        have heq_rest : ∀ j : ℤ,
            ∑ a ∈ sRest, (Finset.univ.filter fun i : Fin (len a) ↦
              topWt a - 2 * ((i : ℕ) : ℤ) = j).card =
            ∑ a ∈ sRest, (Finset.univ.filter fun i : Fin (len a) ↦
              (len a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = j).card := fun j ↦ by
          have h1 := heq' j
          rw [← Finset.sum_filter_add_sum_filter_not s (fun a ↦ len a = Lmax),
            ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ len a = Lmax)] at h1
          have hms : ∑ a ∈ s.filter (fun a ↦ len a = Lmax), (Finset.univ.filter fun i : Fin (len a)
              ↦ topWt a - 2 * ((i : ℕ) : ℤ) = j).card =
              ∑ a ∈ s.filter (fun a ↦ len a = Lmax), (Finset.univ.filter fun i : Fin (len a) ↦
                (len a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = j).card :=
            Finset.sum_congr rfl fun a ha ↦ by
              rw [hmax_eq a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2]
          rw [hms] at h1; exact Nat.add_left_cancel h1
        have hrest := ih sRest.card hsRest_lt sRest rfl
          (fun a ha ↦ hlen' a (Finset.mem_filter.mp ha).1) heq_rest
        intro a ha
        by_cases hl : len a = Lmax
        · exact hmax_eq a ha hl
        · exact hrest a (Finset.mem_filter.mpr ⟨ha, hl⟩)
  exact haux s.card s rfl hlen heq

private lemma finrank_eigenspace_eq_homogeneous_count {q_half α : kˣ}
    (hq : ¬ IsOfFinOrder q_half) {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hN : ρ.IsMonodromy (specialScaleChar (q_half ^ 2)) N)
    {ι : Type*} [Fintype ι] (c : N.JordanChainBasis ι) (topWt : ι → ℤ)
    (hhead : ∀ a : ι, c.head a ∈ End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
      (weightEigenvalue q_half α (topWt a))) (j : ℤ) :
    Module.finrank k
        (End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)) =
      Fintype.card {p : Σ a : ι, Fin (c.len a) // topWt p.1 - 2 * ((p.2 : ℕ) : ℤ) = j} := by
  classical
  have hbasis_wt : ∀ p : Σ a : ι, Fin (c.len a),
      c.basis p ∈ End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
        (weightEigenvalue q_half α (topWt p.1 - 2 * ((p.2 : ℕ) : ℤ))) := fun p ↦ by
    rw [c.basis_apply]
    exact mapsTo_weightEigenspace_pow_of_isMonodromy hN (p.2 : ℕ) (topWt p.1) (hhead p.1)
  have hinj := weightEigenvalue_injective hq α
  let idx := {p : Σ a : ι, Fin (c.len a) // topWt p.1 - 2 * ((p.2 : ℕ) : ℤ) = j}
  let e : End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j) ≃ₗ[k]
      (idx → k) :=
    { toFun := fun v p ↦ c.basis.repr v.1 p.1
      invFun := fun f ↦
        ⟨∑ p : idx, f p • c.basis p.1, Submodule.sum_mem _ fun ⟨q, hq'⟩ _ ↦
          Submodule.smul_mem _ _ (hq' ▸ hbasis_wt q)⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp
      left_inv := fun v ↦ Subtype.ext <| by
        have hzero : ∀ p : Σ a : ι, Fin (c.len a),
            topWt p.1 - 2 * ((p.2 : ℕ) : ℤ) ≠ j → c.basis.repr v.1 p = 0 := fun p hne ↦ by
          have hexp : v.1 = ∑ q : Σ a : ι, Fin (c.len a), c.basis.repr v.1 q • c.basis q :=
            (c.basis.sum_repr v.1).symm
          have hΦv : ρ (Multiplicative.ofAdd (1 : ℤ)) v.1 =
              ∑ q : Σ a : ι, Fin (c.len a),
                (weightEigenvalue q_half α (topWt q.1 - 2 * ((q.2 : ℕ) : ℤ)) *
                  c.basis.repr v.1 q) • c.basis q := by
            conv_lhs => rw [hexp]
            rw [map_sum]; exact Finset.sum_congr rfl fun q _ ↦ by
              rw [map_smul, End.mem_eigenspace_iff.mp (hbasis_wt q), smul_smul, mul_comm]
          have hsmul : weightEigenvalue q_half α j • v.1 =
              ∑ q : Σ a : ι, Fin (c.len a),
                (weightEigenvalue q_half α j * c.basis.repr v.1 q) • c.basis q := by
            conv_lhs => rw [hexp]
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul]
          have hEq := hΦv.symm.trans ((End.mem_eigenspace_iff.mp v.2).trans hsmul)
          have hcoeff := congrArg (fun x ↦ c.basis.repr x p) hEq
          rw [map_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hcoeff
          simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul] at hcoeff
          rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [Finsupp.single_eq_of_ne hqp.symm])
                (by simp),
            Finset.sum_eq_single p (fun q _ hqp ↦ by simp [Finsupp.single_eq_of_ne hqp.symm])
              (by simp)] at hcoeff
          simp only [Finsupp.single_eq_same, mul_one] at hcoeff
          have hsub : (weightEigenvalue q_half α (topWt p.1 - 2 * ((p.2 : ℕ) : ℤ)) -
              weightEigenvalue q_half α j) * c.basis.repr v.1 p = 0 := by
            rw [sub_mul, hcoeff, sub_self]
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun hc ↦ hne (hinj hc))
        conv_rhs => rw [← c.basis.sum_repr v.1]
        rw [← Finset.sum_filter_of_ne (p := fun p : Σ a : ι, Fin (c.len a) ↦
            topWt p.1 - 2 * ((p.2 : ℕ) : ℤ) = j)
          (fun p _ hp ↦ by by_contra hc; exact hp (by rw [hzero p hc, zero_smul]))]
        dsimp only [idx]
        exact (Finset.sum_subtype
          (Finset.univ.filter fun p : Σ a : ι, Fin (c.len a) ↦ topWt p.1 - 2 * ((p.2 : ℕ) : ℤ) = j)
          (fun _ ↦ by simp) (fun p ↦ c.basis.repr v.1 p • c.basis p)).symm
      right_inv := fun f ↦ funext fun p ↦ by
        dsimp only
        rw [map_sum, Finsupp.finsetSum_apply]
        simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp
          simp [Finsupp.single_eq_of_ne (show p.1 ≠ q.1 from fun hc ↦ hqp (Subtype.ext hc.symm))]
        · intro habs; exact False.elim (habs (Finset.mem_univ _)) }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]

private lemma isIntertwining_multiplicativeInt_of_one {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module k V₁] [AddCommGroup V₂] [Module k V₂] {ρ₁ : Representation k (Multiplicative ℤ) V₁}
    {ρ₂ : Representation k (Multiplicative ℤ) V₂} (e : V₁ ≃ₗ[k] V₂)
    (h1 : e.toLinearMap ∘ₗ ρ₁ (Multiplicative.ofAdd (1 : ℤ)) =
      ρ₂ (Multiplicative.ofAdd (1 : ℤ)) ∘ₗ e.toLinearMap) :
    ∀ w : Multiplicative ℤ, e.toLinearMap ∘ₗ ρ₁ w = ρ₂ w ∘ₗ e.toLinearMap := by
  have h1_ap : ∀ v, e (ρ₁ (Multiplicative.ofAdd (1 : ℤ)) v) =
      ρ₂ (Multiplicative.ofAdd (1 : ℤ)) (e v) := fun v ↦ LinearMap.congr_fun h1 v
  have hinv_ap : ∀ v, e (ρ₁ (Multiplicative.ofAdd (1 : ℤ))⁻¹ v) =
      ρ₂ (Multiplicative.ofAdd (1 : ℤ))⁻¹ (e v) := fun v ↦ by
    have h := h1_ap (ρ₁ (Multiplicative.ofAdd (1 : ℤ))⁻¹ v)
    rw [Representation.self_inv_apply] at h
    have h2 := congrArg (ρ₂ (Multiplicative.ofAdd (1 : ℤ))⁻¹) h
    rw [Representation.inv_self_apply] at h2; exact h2.symm
  have hpow : ∀ n : ℕ, ∀ v, e (ρ₁ (Multiplicative.ofAdd (1 : ℤ) ^ n) v) =
      ρ₂ (Multiplicative.ofAdd (1 : ℤ) ^ n) (e v) := fun n ↦ by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro v; rw [pow_succ', map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, h1_ap, ih]
  have hzpow : ∀ z : ℤ, ∀ v, e (ρ₁ (Multiplicative.ofAdd (1 : ℤ) ^ z) v) =
      ρ₂ (Multiplicative.ofAdd (1 : ℤ) ^ z) (e v) := fun z ↦ by
    cases z with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      intro v; rw [zpow_negSucc, ← inv_pow]
      induction n with
      | zero => simpa using hinv_ap v
      | succ n ih =>
        rw [pow_succ', map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hinv_ap, ih]
  intro w; apply LinearMap.ext; intro v
  have hw : w = Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd w :=
    Multiplicative.toAdd.injective (by simp)
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  exact hzpow (Multiplicative.toAdd w) v

/-- **Single-Orbit Classification and Local $L$-Factor Theorem.** For a finite-dimensional
weight-monodromy pure Weil–Deligne representation $(\rho, N)$ of $\mathbb{Z}$ with respect to
$\chi_{q_{1/2}^2}$ ($q_{1/2}$ non-torsion) whose Frobenius eigenspace dimensions match
`segmentWeightMult lengths`, every Jordan-chain basis of $N$ has block counts determined by
`lengths`, $(\rho, N)$ is Weil–Deligne isomorphic to `centeredSegmentFamilyRep q_half α lengths`,
and the inverse local $L$-factor is $\prod_a (1 - \alpha q_{1/2}^{-(\ell(a) - 1)} X)$. -/
theorem weilDeligne_classification_of_isWeightMonodromyPure [FiniteDimensional k V]
    {q_half α : kˣ} (hq : ¬ IsOfFinOrder q_half) {w₀ : ℤ}
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hWD : ρ.IsWeilDeligne (specialScaleChar (q_half ^ 2)) N)
    (hpure : IsWeightMonodromyPure q_half α w₀ ρ N)
    {t : ℕ} (lengths : Fin t → ℕ) (hlen : ∀ a : Fin t, 1 ≤ lengths a)
    (hmatch : ∀ j : ℤ,
      Module.finrank k
        (End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)) =
      segmentWeightMult lengths j)
    {ι : Type*} [Fintype ι] (c : N.JordanChainBasis ι) :
    (∀ L : ℕ, 1 ≤ L → jordanBlockCount c L = Fintype.card {a : Fin t // lengths a = L}) ∧
      (∀ r : ℕ, Module.finrank k (LinearMap.range (N ^ r)) = segmentMonodromyRank lengths r) ∧
      (∃ e : ρ.Equiv (centeredSegmentFamilyRep q_half α lengths),
        e.toIntertwiningMap.IsWeilDeligneHom N (segmentFamilyMonodromy lengths)) ∧
      Representation.weilDeligneInvLFactor ⊥ hWD.isMonodromy (Multiplicative.ofAdd (1 : ℤ)) =
        ∏ a : Fin t, (1 - Polynomial.C ((α * q_half ^ (-((lengths a : ℤ) - 1)) : kˣ) : k) *
          Polynomial.X) := by
  classical
  have hwt_eq : ∀ j : ℤ,
      monodromyGradedDim N w₀ j =
        monodromyGradedDim (segmentFamilyMonodromy (k := k) lengths) w₀ j := fun j ↦ by
    rw [monodromyGradedDim_segmentFamilyMonodromy lengths hlen w₀ j, ← hmatch j,
      (isWeightMonodromyPure_iff.mp hpure).2 j]
  let cSeg := segmentFamilyJordanChainBasis (k := k) lengths hlen
  have hrig := jordanBlockCount_eq_of_weightMult_eq c cSeg hwt_eq
  have hblock : ∀ L : ℕ, 1 ≤ L → jordanBlockCount c L = Fintype.card {a : Fin t // lengths a = L} :=
    fun L hL ↦ by
      rw [hrig.1 L hL, jordanBlockCount_def]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun a ↦ by
        rw [segmentFamilyJordanChainBasis_len])
  have hrank : ∀ r : ℕ,
      Module.finrank k (LinearMap.range (N ^ r)) = segmentMonodromyRank lengths r := fun r ↦ by
    rw [hrig.2.1 r, finrank_range_segmentFamilyMonodromy_pow]
  obtain ⟨ι₀, _, c₀, topWt, hhead⟩ :=
    exists_homogeneous_jordanChainBasis hq hWD (isWeightMonodromyPure_iff.mp hpure).1
  have hcard_eq : ∀ j : ℤ,
      ∑ a : ι₀, (Finset.univ.filter fun i : Fin (c₀.len a) ↦
        topWt a - 2 * ((i : ℕ) : ℤ) = j).card =
      ∑ a : ι₀, (Finset.univ.filter fun i : Fin (c₀.len a) ↦
        (c₀.len a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ) = j).card := fun j ↦ by
    have h1 := finrank_eigenspace_eq_homogeneous_count hq hWD.isMonodromy c₀ topWt hhead j
    rw [(isWeightMonodromyPure_iff.mp hpure).2 j, monodromyGradedDim_eq_jordanWeightMult c₀ w₀ j,
      jordanWeightMult_def] at h1
    have hrew : ∀ f : (Σ a : ι₀, Fin (c₀.len a)) → ℤ,
        Fintype.card {p : Σ a : ι₀, Fin (c₀.len a) // f p = j} =
          ∑ a : ι₀, (Finset.univ.filter fun i : Fin (c₀.len a) ↦ f ⟨a, i⟩ = j).card := fun f ↦ by
      rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun a _ ↦ (Finset.card_filter _ _).symm
    rw [hrew (fun p ↦ topWt p.1 - 2 * ((p.2 : ℕ) : ℤ)),
      hrew (fun p ↦ (c₀.len p.1 : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ))] at h1
    exact h1.symm
  have htop : ∀ a : ι₀, topWt a = (c₀.len a : ℤ) - 1 := fun a ↦
    topWt_eq_len_sub_one_finset c₀.len topWt Finset.univ (fun b _ ↦ c₀.len_pos b) hcard_eq a
      (Finset.mem_univ a)
  have hrig₀ := jordanBlockCount_eq_of_weightMult_eq c₀ cSeg hwt_eq
  have hdim₀ : Module.finrank k V = Module.finrank k (∀ a : Fin t, Fin (lengths a) → k) := by
    have h0 := hrig₀.2.1 0; rw [c₀.finrank_range_pow 0, cSeg.finrank_range_pow 0] at h0
    simpa [c₀.finrank_eq_sum_len, cSeg.finrank_eq_sum_len] using h0
  have hker₀ : ∀ r : ℕ, Module.finrank k (LinearMap.ker (N ^ r)) =
      Module.finrank k (LinearMap.ker (segmentFamilyMonodromy (k := k) lengths ^ r)) := fun r ↦ by
    have h1 := LinearMap.finrank_range_add_finrank_ker (N ^ r)
    have h2 := LinearMap.finrank_range_add_finrank_ker (segmentFamilyMonodromy (k := k) lengths ^ r)
    have hr := hrig₀.2.1 r; omega
  obtain ⟨σ, hσ⟩ := c₀.exists_equiv_len_eq cSeg hker₀
  let lin : V ≃ₗ[k] (∀ a : Fin t, Fin (lengths a) → k) := c₀.equiv cSeg σ hσ
  have hlin_N : lin.toLinearMap ∘ₗ N = segmentFamilyMonodromy lengths ∘ₗ lin.toLinearMap :=
    LinearMap.ext fun v ↦ (c₀.apply_equiv cSeg σ hσ v).symm
  have hlin_Φ : lin.toLinearMap ∘ₗ ρ (Multiplicative.ofAdd (1 : ℤ)) =
      centeredSegmentFamilyRep q_half α lengths (Multiplicative.ofAdd (1 : ℤ)) ∘ₗ
        lin.toLinearMap := by
    apply c₀.basis.ext; intro ⟨a, i⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, c₀.basis_apply]
    have hmem : (N ^ (i : ℕ)) (c₀.head a) ∈ End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
        (weightEigenvalue q_half α ((c₀.len a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ))) := by
      have h := mapsTo_weightEigenspace_pow_of_isMonodromy hWD.isMonodromy (i : ℕ) (topWt a)
        (hhead a)
      rwa [htop a] at h
    rw [End.mem_eigenspace_iff.mp hmem, map_smul]
    change weightEigenvalue q_half α ((c₀.len a : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) •
        lin ((N ^ (i : ℕ)) (c₀.head a)) =
      centeredSegmentFamilyRep q_half α lengths (Multiplicative.ofAdd (1 : ℤ))
        (lin ((N ^ (i : ℕ)) (c₀.head a)))
    rw [show lin ((N ^ (i : ℕ)) (c₀.head a)) =
        (segmentFamilyMonodromy (k := k) lengths ^ (i : ℕ)) (cSeg.head (σ a)) from
      c₀.equiv_pow_apply_head cSeg σ hσ a (i : ℕ)]
    have hlen_σ : lengths (σ a) = c₀.len a := by
      simpa [cSeg, segmentFamilyJordanChainBasis_len] using hσ a
    have hi_lt : (i : ℕ) < lengths (σ a) := hlen_σ.symm ▸ i.2
    rw [show cSeg.head (σ a) = segmentBasisVec lengths (σ a) ⟨0, hlen (σ a)⟩ from
      segmentFamilyJordanChainBasis_head lengths hlen (σ a),
      segmentFamilyMonodromy_pow_head lengths hlen (σ a) (i : ℕ)]
    simp only [hi_lt, ↓reduceDIte]
    ext b s
    rw [centeredSegmentFamilyRep_apply, centeredSp_apply_one, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, segmentBasisVec_apply]
    by_cases hb : b = σ a
    · subst hb; by_cases hs : s = ⟨(i : ℕ), hi_lt⟩
      · subst hs; simp [hlen_σ]
      · simp [hs]
    · simp [hb]
  let e : ρ.Equiv (centeredSegmentFamilyRep q_half α lengths) :=
    { toLinearEquiv := lin
      isIntertwining' := fun w ↦ isIntertwining_multiplicativeInt_of_one lin hlin_Φ w }
  have heWD : e.toIntertwiningMap.IsWeilDeligneHom N (segmentFamilyMonodromy lengths) :=
    Representation.IntertwiningMap.isWeilDeligneHom_iff.mpr hlin_N
  have hL : Representation.weilDeligneInvLFactor ⊥ hWD.isMonodromy (Multiplicative.ofAdd (1 : ℤ)) =
      ∏ a : Fin t, (1 - Polynomial.C ((α * q_half ^ (-((lengths a : ℤ) - 1)) : kˣ) : k) *
        Polynomial.X) := by
    rw [e.weilDeligneInvLFactor_eq ⊥ hWD.isMonodromy
        (isWeilDeligne_centeredSegmentFamilyRep q_half α lengths).isMonodromy heWD,
      weilDeligneInvLFactor_centeredSegmentFamilyRep q_half α lengths hlen]
  exact ⟨hblock, hrank, ⟨e, heWD⟩, hL⟩

/-- **Steinberg Special-Case Characterization.** Weight-monodromy purity holds automatically when
$N^{n-1} \neq 0$ on an $n$-dimensional Weil–Deligne representation with one-dimensional
Frobenius eigenspaces at weights $n - 1 - 2i$, yielding a Weil–Deligne isomorphism with
$\mathrm{Sp}^{\circ}_{q_{1/2}, \alpha}(n)$ and inverse local $L$-factor
$1 - \alpha q_{1/2}^{-(n - 1)} X$. -/
theorem localCompatibility_steinberg_unconditional [FiniteDimensional k V] {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank k V = n) {q_half α : kˣ} (hq : ¬ IsOfFinOrder q_half)
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hWD : ρ.IsWeilDeligne (specialScaleChar (q_half ^ 2)) N)
    (heig : ∀ i : Fin n,
      Module.finrank k
        (End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
          (weightEigenvalue q_half α ((n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)))) = 1)
    (hN : N ^ (n - 1) ≠ 0) :
    IsWeightMonodromyPure q_half α 0 ρ N ∧
      (∀ r : ℕ, Module.finrank k (LinearMap.range (N ^ r)) = n - r) ∧
      (∃ e : ρ.Equiv (centeredSp q_half α n),
        e.toIntertwiningMap.IsWeilDeligneHom N (specialMonodromy n)) ∧
      Representation.weilDeligneInvLFactor ⊥ hWD.isMonodromy (Multiplicative.ofAdd (1 : ℤ)) =
        1 - Polynomial.C ((α * q_half ^ (-((n : ℤ) - 1)) : kˣ) : k) * Polynomial.X := by
  classical
  let E : ℤ → Submodule k V := fun j ↦
    End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)
  let wt : Fin n → ℤ := fun i ↦ (n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)
  have hwt_inj : Function.Injective wt := fun i₁ i₂ h ↦ Fin.ext (by dsimp only [wt] at h; omega)
  have hind : iSupIndep E := iSupIndep_weightEigenspace hq α _
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose v hv using fun i : Fin n ↦
    Submodule.exists_mem_ne_zero_of_ne_bot (show E (wt i) ≠ ⊥ from fun h ↦ by
      have h1 := heig i; rw [show End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
        (weightEigenvalue q_half α ((n : ℤ) - 1 - 2 * ((i : ℕ) : ℤ))) = E (wt i) from rfl,
        h, finrank_bot] at h1; omega)
  have hli : LinearIndependent k v :=
    End.eigenvectors_linearIndependent' (ρ (Multiplicative.ofAdd (1 : ℤ)))
      (fun i ↦ weightEigenvalue q_half α (wt i)) ((weightEigenvalue_injective hq α).comp hwt_inj)
      v (fun i ↦ hv i)
  have htop_wt : (⨆ i : Fin n, E (wt i)) = ⊤ := top_unique <| by
    rw [← hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim]), Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact Submodule.mem_iSup_of_mem i (hv i).1
  have hss : (⨆ j : ℤ, E j) = ⊤ :=
    top_unique (htop_wt ▸ iSup_le fun i ↦ le_iSup E (wt i))
  have heig_all : ∀ j : ℤ, Module.finrank k (E j) = segmentWeightMult (fun _ : Fin 1 ↦ n) j := by
    intro j; rw [segmentWeightMult_def]
    by_cases hmem : ∃ i : Fin n, wt i = j
    · obtain ⟨i, rfl⟩ := hmem; rw [heig i]; symm; rw [Fintype.card_eq_one_iff]
      refine ⟨⟨⟨0, i⟩, rfl⟩, fun ⟨⟨a, i'⟩, hi'⟩ ↦ Subtype.ext <| Sigma.ext (Fin.eq_zero a) ?_⟩
      have ha : a = 0 := Fin.eq_zero a; subst ha; exact heq_of_eq (hwt_inj hi')
    · push Not at hmem
      have hEj : E j = ⊥ := by
        have hdisj : Disjoint (E j) (⨆ i : Fin n, E (wt i)) :=
          (hind j).mono_right <| iSup_le fun i ↦ le_iSup₂_of_le (wt i) (hmem i) le_rfl
        rw [htop_wt, disjoint_top] at hdisj; exact hdisj
      rw [hEj, finrank_bot]; symm
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨_, i⟩, hi⟩ ↦ hmem i hi⟩
  obtain ⟨ι, _, ⟨c⟩⟩ := End.exists_jordanChainBasis hWD.isNilpotent
  have hex_ge : ∃ a₀ : ι, n ≤ c.len a₀ := by
    by_contra hall; push Not at hall
    exact hN <| c.basis.ext fun ⟨a, i⟩ ↦ by
      rw [c.pow_apply_basis, LinearMap.zero_apply]
      have := hall a; simp [show ¬ (i : ℕ) + (n - 1) < c.len a by omega]
  obtain ⟨a₀, ha₀⟩ := hex_ge
  have hsum_len : ∑ a : ι, c.len a = n := by rw [← c.finrank_eq_sum_len, hdim]
  have huniq : ∀ a : ι, a = a₀ := fun a ↦ by
    by_contra hne
    have hle : c.len a₀ + c.len a ≤ ∑ b : ι, c.len b := by
      have hsum2 := Finset.sum_le_sum_of_subset (f := c.len)
        (Finset.subset_univ ({a₀, a} : Finset ι))
      rwa [Finset.sum_pair (Ne.symm hne)] at hsum2
    have := c.len_pos a; omega
  have hlen_a₀ : c.len a₀ = n := by
    have h1 := Finset.sum_eq_single a₀ (fun a _ hne ↦ (hne (huniq a)).elim)
      (fun habs ↦ (habs (Finset.mem_univ a₀)).elim) (f := c.len)
    omega
  have hpure : IsWeightMonodromyPure q_half α 0 ρ N := by
    rw [isWeightMonodromyPure_iff]; refine ⟨hss, fun j ↦ ?_⟩
    rw [heig_all j, monodromyGradedDim_eq_jordanWeightMult c 0 j,
      jordanWeightMult_def, segmentWeightMult_def]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨_, i⟩, hi⟩ ↦ ⟨⟨a₀, ⟨(i : ℕ), by omega⟩⟩, by dsimp only at hi ⊢; omega⟩
        invFun := fun ⟨⟨a, i⟩, hi⟩ ↦
          ⟨⟨0, ⟨(i : ℕ), by have ha := huniq a; subst ha; have := i.2; omega⟩⟩,
           by have ha := huniq a; subst ha; dsimp only at hi ⊢; omega⟩
        left_inv := fun ⟨⟨a, _⟩, _⟩ ↦ by have ha : a = 0 := Fin.eq_zero a; subst ha; rfl
        right_inv := fun ⟨⟨a, _⟩, _⟩ ↦ by have ha := huniq a; subst ha; rfl }
  have hmain := weilDeligne_classification_of_isWeightMonodromyPure hq hWD hpure
    (fun _ : Fin 1 ↦ n) (fun _ ↦ hn) heig_all c
  obtain ⟨e₁, he₁⟩ := hmain.2.2.1
  let e₂ : (centeredSegmentFamilyRep q_half α (fun _ : Fin 1 ↦ n)).Equiv (centeredSp q_half α n) :=
    { toLinearEquiv :=
        { toFun := fun f ↦ f 0, invFun := fun v _ ↦ v, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl, left_inv := fun f ↦ funext fun a ↦ by rw [Fin.eq_zero a],
          right_inv := fun _ ↦ rfl }
      isIntertwining' := fun w ↦ by
        apply LinearMap.ext; intro f; ext i
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        exact congrFun (centeredSegmentFamilyRep_apply q_half α (fun _ : Fin 1 ↦ n) w f 0) i }
  have he₂ : e₂.toIntertwiningMap.IsWeilDeligneHom (segmentFamilyMonodromy (fun _ : Fin 1 ↦ n))
      (specialMonodromy n) := by
    rw [Representation.IntertwiningMap.isWeilDeligneHom_iff]
    apply LinearMap.ext; intro f; ext i; simp [e₂, segmentFamilyMonodromy_apply]
  refine ⟨hpure, fun r ↦ ?_, ⟨e₁.trans e₂, he₂.comp he₁⟩, ?_⟩
  · rw [hmain.2.1 r, segmentMonodromyRank_def, Fin.sum_univ_one]
  · rw [hmain.2.2.2, Fin.prod_univ_one]

/-- **Unramified Scalar-Frobenius Characterization.** When $\rho(\Phi) = \alpha \cdot 1$ and
$q_{1/2}^2 \neq 1$, any $\chi_{q_{1/2}^2}$-monodromy operator vanishes ($N = 0$),
$(\rho, N)$ is Weil–Deligne isomorphic to the $n$-fold trivial-monodromy representation of scalar
Frobenius $\alpha$, and the inverse local $L$-factor is $(1 - \alpha X)^n$. -/
theorem localCompatibility_unramified_unconditional [FiniteDimensional k V] {n : ℕ}
    (hdim : Module.finrank k V = n) {q_half α : kˣ} (hq2 : q_half ^ 2 ≠ 1)
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hN : ρ.IsMonodromy (specialScaleChar (q_half ^ 2)) N)
    (hFrob : ρ (Multiplicative.ofAdd (1 : ℤ)) = (α : k) • (1 : End k V)) :
    N = 0 ∧
      (¬ IsOfFinOrder q_half → IsWeightMonodromyPure q_half α 0 ρ N) ∧
      (∃ e : ρ.Equiv (centeredSegmentFamilyRep q_half α (fun _ : Fin n ↦ 1)),
        e.toIntertwiningMap.IsWeilDeligneHom N (segmentFamilyMonodromy (fun _ : Fin n ↦ 1))) ∧
      Representation.weilDeligneInvLFactor ⊥ hN (Multiplicative.ofAdd (1 : ℤ)) =
        (1 - Polynomial.C (α : k) * Polynomial.X) ^ n := by
  have hN0 : N = 0 := by
    apply LinearMap.ext; intro v
    have hrel := hN.apply (Multiplicative.ofAdd (1 : ℤ)) v; rw [hFrob] at hrel
    simp only [LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_smul,
      val_specialScaleChar_apply, toAdd_ofAdd, zpow_neg_one] at hrel
    have hsub : ((α : k) - (((q_half ^ 2)⁻¹ : kˣ) : k) * (α : k)) • N v = 0 := by
      rw [sub_smul, hrel, sub_self]
    have hne : ((α : k) - (((q_half ^ 2)⁻¹ : kˣ) : k) * (α : k)) ≠ 0 := fun hz ↦ by
      have heq : (1 - (((q_half ^ 2)⁻¹ : kˣ) : k)) * (α : k) = 0 := by rwa [sub_mul, one_mul]
      exact hq2 (inv_eq_one.mp (Units.ext
        (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right α.ne_zero)).symm))
    exact (smul_eq_zero.mp hsub).resolve_left hne
  subst hN0
  let lin : V ≃ₗ[k] (∀ _ : Fin n, Fin 1 → k) :=
    (Module.finBasisOfFinrankEq k V hdim).equivFun.trans
      { toFun := fun f a _ ↦ f a, invFun := fun g a ↦ g a 0,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun g ↦ funext fun a ↦ funext fun i ↦ by
          rw [Fin.eq_zero i] }
  have hseg0 : segmentFamilyMonodromy (k := k) (fun _ : Fin n ↦ 1) = 0 := by
    apply LinearMap.ext; intro v; ext a i
    rw [segmentFamilyMonodromy_apply, specialMonodromy_apply, Fin.eq_zero i]; simp
  have hlin_Φ : lin.toLinearMap ∘ₗ ρ (Multiplicative.ofAdd (1 : ℤ)) =
      centeredSegmentFamilyRep q_half α (fun _ : Fin n ↦ 1) (Multiplicative.ofAdd (1 : ℤ)) ∘ₗ
        lin.toLinearMap := by
    apply LinearMap.ext; intro v; ext a i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hFrob, LinearMap.smul_apply, one_apply_eq_self,
      map_smul, centeredSegmentFamilyRep_apply, centeredSp_apply_one, Fin.eq_zero i]
    simp [weightEigenvalue_def]
  let e : ρ.Equiv (centeredSegmentFamilyRep q_half α (fun _ : Fin n ↦ 1)) :=
    { toLinearEquiv := lin
      isIntertwining' := fun w ↦ isIntertwining_multiplicativeInt_of_one lin hlin_Φ w }
  have heWD : e.toIntertwiningMap.IsWeilDeligneHom 0 (segmentFamilyMonodromy (fun _ : Fin n ↦ 1))
    := by
    rw [Representation.IntertwiningMap.isWeilDeligneHom_iff, hseg0]; simp
  have hL : Representation.weilDeligneInvLFactor ⊥ hN (Multiplicative.ofAdd (1 : ℤ)) =
      (1 - Polynomial.C (α : k) * Polynomial.X) ^ n := by
    rw [e.weilDeligneInvLFactor_eq ⊥ hN
        (isWeilDeligne_centeredSegmentFamilyRep q_half α (fun _ : Fin n ↦ 1)).isMonodromy heWD,
      weilDeligneInvLFactor_centeredSegmentFamilyRep q_half α (fun _ : Fin n ↦ 1) (fun _ ↦ le_rfl)]
    simp [Finset.prod_const]
  have hpure : ¬ IsOfFinOrder q_half → IsWeightMonodromyPure q_half α 0 ρ 0 := fun hq ↦ by
    rw [isWeightMonodromyPure_iff]
    have hE0 : End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
        (weightEigenvalue q_half α 0) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
      rw [End.mem_eigenspace_iff, hFrob, LinearMap.smul_apply, one_apply_eq_self,
        weightEigenvalue_def]; simp
    refine ⟨top_unique (hE0 ▸ le_iSup (fun j : ℤ ↦
        End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)) (0 : ℤ)),
      fun j ↦ ?_⟩
    have hcomm : lin.toLinearMap ∘ₗ (0 : End k V) =
        segmentFamilyMonodromy (k := k) (fun _ : Fin n ↦ 1) ∘ₗ lin.toLinearMap := by
      rw [hseg0]; simp
    rw [monodromyGradedDim_eq_of_equiv IsNilpotent.zero lin hcomm 0 j,
      monodromyGradedDim_segmentFamilyMonodromy (fun _ : Fin n ↦ 1) (fun _ ↦ le_rfl) 0 j,
      segmentWeightMult_def]
    by_cases hj : j = 0
    · subst hj; rw [hE0, finrank_top, hdim]; symm
      have hcard : Fintype.card {p : Σ _ : Fin n, Fin 1 //
            ((1 : ℕ) : ℤ) - 1 - 2 * ((p.2 : ℕ) : ℤ) = 0} =
          Fintype.card (Fin n) := Fintype.card_congr
        { toFun := fun p ↦ p.1.1, invFun := fun a ↦ ⟨⟨a, 0⟩, by simp⟩
          left_inv := fun ⟨⟨a, i⟩, _⟩ ↦
            Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.eq_zero i).symm))
          right_inv := fun _ ↦ rfl }
      rw [hcard]; simp
    · have hne : weightEigenvalue q_half α j ≠ (α : k) := fun hc ↦
        hj (weightEigenvalue_injective hq α (hc.trans (by simp [weightEigenvalue_def])))
      have hEj : End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
          (weightEigenvalue q_half α j) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro v hv
        rw [End.mem_eigenspace_iff, hFrob, LinearMap.smul_apply, one_apply_eq_self] at hv
        exact (smul_eq_zero.mp (show ((α : k) - weightEigenvalue q_half α j) • v = 0 by
          rw [sub_smul, hv, sub_self])).resolve_left (sub_ne_zero.mpr hne.symm)
      rw [hEj, finrank_bot]; symm
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨_, i⟩, hi⟩ ↦
        hj (by have := Fin.eq_zero i; subst this; simp at hi; exact hi.symm)⟩
  exact ⟨rfl, hpure, ⟨e, heWD⟩, hL⟩

end LocalCompatibilityMain

/-! ### Multi-Orbit Weight-Monodromy Decomposition -/

section MultiOrbitDecomposition

section PiRepresentation

variable {k W κ : Type*} {U : κ → Type*}

/-- Direct product of representations on a dependent function space `∀ c : κ, U c`. -/
def piRepresentation [CommSemiring k] [Monoid W] [∀ c, AddCommMonoid (U c)]
    [∀ c, Module k (U c)] (ρs : ∀ c : κ, Representation k W (U c)) :
    Representation k W (∀ c : κ, U c) where
  toFun w := LinearMap.piMap fun c ↦ ρs c w
  map_one' := by apply LinearMap.ext; intro v; ext c; simp
  map_mul' a b := by apply LinearMap.ext; intro v; ext c; simp [map_mul]

@[simp, grind =] theorem piRepresentation_apply [CommSemiring k] [Monoid W]
    [∀ c, AddCommMonoid (U c)] [∀ c, Module k (U c)]
    (ρs : ∀ c : κ, Representation k W (U c)) (w : W) (v : ∀ c : κ, U c) (c : κ) :
    piRepresentation ρs w v c = ρs c w (v c) := by unfold piRepresentation; rfl

/-- A componentwise $\chi$-monodromy family induces a $\chi$-monodromy operator on
`piRepresentation`. -/
theorem isMonodromy_piRepresentation [CommSemiring k] [Monoid W] [∀ c, AddCommMonoid (U c)]
    [∀ c, Module k (U c)] (ρs : ∀ c : κ, Representation k W (U c))
    (Ns : ∀ c : κ, End k (U c)) {χ : W →* kˣ}
    (hNs : ∀ c : κ, (ρs c).IsMonodromy χ (Ns c)) :
    (piRepresentation ρs).IsMonodromy χ (LinearMap.piMap Ns) := by
  rw [Representation.isMonodromy_iff]
  intro w; apply LinearMap.ext; intro v; ext c
  exact (hNs c).apply w (v c)

private lemma piMap_pow [Semiring k] [∀ c, AddCommMonoid (U c)] [∀ c, Module k (U c)]
    (Ns : ∀ c : κ, End k (U c)) (r : ℕ) :
    LinearMap.piMap Ns ^ r = LinearMap.piMap fun c ↦ Ns c ^ r := by
  induction r with
  | zero => apply LinearMap.ext; intro v; ext c; simp
  | succ r ih =>
    rw [pow_succ', ih]
    apply LinearMap.ext; intro v; ext c
    simp [pow_succ']

/-- A finite family of Weil–Deligne representations induces a Weil–Deligne representation on
`piRepresentation`. -/
theorem isWeilDeligne_piRepresentation [CommSemiring k] [Monoid W] [Finite κ]
    [∀ c, AddCommMonoid (U c)] [∀ c, Module k (U c)]
    (ρs : ∀ c : κ, Representation k W (U c)) (Ns : ∀ c : κ, End k (U c)) {χ : W →* kˣ}
    (hWD : ∀ c : κ, (ρs c).IsWeilDeligne χ (Ns c)) :
    (piRepresentation ρs).IsWeilDeligne χ (LinearMap.piMap Ns) := by
  classical
  let _ := Fintype.ofFinite κ
  refine Representation.isWeilDeligne_iff.mpr ⟨?_, isMonodromy_piRepresentation ρs Ns
    fun c ↦ (hWD c).isMonodromy⟩
  choose m hm using fun c ↦ (hWD c).isNilpotent
  refine ⟨Finset.univ.sup m, ?_⟩
  rw [piMap_pow]; apply LinearMap.ext; intro v; ext c
  have hle : m c ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ c)
  change (Ns c ^ Finset.univ.sup m) (v c) = 0
  have hpow : Ns c ^ Finset.univ.sup m = Ns c ^ (Finset.univ.sup m - m c) * Ns c ^ m c := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_apply_eq_comp, hm c, LinearMap.zero_apply, map_zero]

private lemma projectiveCharpolyRev_eq_one_of_subsingleton [Field k] {M : Type*} [AddCommGroup M]
    [Module k M] [Subsingleton M] (f : End k M) : LinearMap.projectiveCharpolyRev f = 1 := by
  have : IsEmpty (Module.Free.ChooseBasisIndex k M) :=
    ⟨fun i ↦ (Module.Free.chooseBasis k M).ne_zero i (Subsingleton.elim _ _)⟩
  rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, LinearMap.charpoly_def,
    Matrix.charpoly, Matrix.charmatrix, Matrix.det_isEmpty, ← Polynomial.C_1,
    Polynomial.reverse_C]

private lemma weilDeligneInvLFactor_piRepresentation_fin [Field k] [Group W] (I : Subgroup W)
    [I.Normal] {χ : W →* kˣ} :
    ∀ {n : ℕ} {U : Fin n → Type*} [∀ c, AddCommGroup (U c)] [∀ c, Module k (U c)]
      [∀ c, FiniteDimensional k (U c)] {ρs : ∀ c, Representation k W (U c)}
      {Ns : ∀ c, End k (U c)} (hNs : ∀ c, (ρs c).IsMonodromy χ (Ns c)) (Φ : W),
      Representation.weilDeligneInvLFactor I (isMonodromy_piRepresentation ρs Ns hNs) Φ =
        ∏ c : Fin n, Representation.weilDeligneInvLFactor I (hNs c) Φ
  | 0, _, _, _, _, ρs, Ns, hNs, Φ => by
    rw [Finset.prod_eq_one (fun c _ ↦ Fin.elim0 c), Representation.weilDeligneInvLFactor_def]
    exact projectiveCharpolyRev_eq_one_of_subsingleton _
  | n + 1, U, _, _, _, ρs, Ns, hNs, Φ => by
    let e : (piRepresentation ρs).Equiv
        ((ρs 0).prod (piRepresentation fun i : Fin n ↦ ρs i.succ)) :=
      { toLinearEquiv :=
          { toFun := fun v ↦ (v 0, fun i ↦ v i.succ)
            invFun := fun p ↦ Fin.cases p.1 p.2
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun v ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
            right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
        isIntertwining' := fun w ↦ by
          apply LinearMap.ext; intro v; ext <;> rfl }
    have he : e.toIntertwiningMap.IsWeilDeligneHom (LinearMap.piMap Ns)
        ((Ns 0).prodMap (LinearMap.piMap fun i : Fin n ↦ Ns i.succ)) := by
      rw [Representation.IntertwiningMap.isWeilDeligneHom_iff]
      apply LinearMap.ext; intro v; ext <;> rfl
    have hrest := isMonodromy_piRepresentation (fun i : Fin n ↦ ρs i.succ)
      (fun i : Fin n ↦ Ns i.succ) (fun i ↦ hNs i.succ)
    rw [e.weilDeligneInvLFactor_eq I (isMonodromy_piRepresentation ρs Ns hNs)
        (Representation.isMonodromy_prod_iff.mpr ⟨hNs 0, hrest⟩) he,
      Representation.weilDeligneInvLFactor_prod I (hNs 0) hrest Φ,
      weilDeligneInvLFactor_piRepresentation_fin I (fun i ↦ hNs i.succ) Φ, Fin.prod_univ_succ]

/-- Direct-product multiplicativity of inverse local $L$-polynomials over an arbitrary finite
index type. -/
theorem weilDeligneInvLFactor_piRepresentation [Field k] [Group W] [Fintype κ]
    (I : Subgroup W) [I.Normal] {χ : W →* kˣ} {U : κ → Type*} [∀ c, AddCommGroup (U c)]
    [∀ c, Module k (U c)] [∀ c, FiniteDimensional k (U c)]
    {ρs : ∀ c, Representation k W (U c)} {Ns : ∀ c, End k (U c)}
    (hNs : ∀ c, (ρs c).IsMonodromy χ (Ns c)) (Φ : W) :
    Representation.weilDeligneInvLFactor I (isMonodromy_piRepresentation ρs Ns hNs) Φ =
      ∏ c : κ, Representation.weilDeligneInvLFactor I (hNs c) Φ := by
  let σ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let lin : (∀ c : κ, U c) ≃ₗ[k] (∀ i : Fin (Fintype.card κ), U (σ i)) :=
    (LinearEquiv.piCongrLeft k U σ).symm
  have hlin_def : ∀ (v : ∀ c : κ, U c) (i : Fin (Fintype.card κ)), lin v i = v (σ i) := by
    intro v i
    have hv := congrFun (lin.symm_apply_apply v) (σ i)
    have h1 : LinearEquiv.piCongrLeft k U σ (lin v) (σ i) = lin v i :=
      Equiv.piCongrLeft_apply_apply (fun c ↦ U c) σ (lin v) i
    simpa [lin, h1] using hv
  let e : (piRepresentation ρs).Equiv (piRepresentation fun i ↦ ρs (σ i)) :=
    { toLinearEquiv := lin
      isIntertwining' := fun w ↦ by
        apply LinearMap.ext; intro v; ext i
        simp [hlin_def] }
  have he : e.toIntertwiningMap.IsWeilDeligneHom (LinearMap.piMap Ns)
      (LinearMap.piMap fun i ↦ Ns (σ i)) := by
    rw [Representation.IntertwiningMap.isWeilDeligneHom_iff]
    apply LinearMap.ext; intro v; ext i
    simp [e, hlin_def]
  rw [e.weilDeligneInvLFactor_eq I (isMonodromy_piRepresentation ρs Ns hNs)
      (isMonodromy_piRepresentation _ _ fun i ↦ hNs (σ i)) he,
    weilDeligneInvLFactor_piRepresentation_fin I (fun i ↦ hNs (σ i)) Φ]
  exact Fintype.prod_equiv σ _ (fun c ↦ Representation.weilDeligneInvLFactor I (hNs c) Φ)
    (fun _ ↦ rfl)

end PiRepresentation

section OrbitSubspace

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The $\alpha$-orbit Frobenius eigenspace
$\bigvee_{j \in \mathbb{Z}} \ker(\rho(\Phi) - \alpha q_{1/2}^j)$. -/
def weightOrbitSubspace (q_half α : kˣ) (ρ : Representation k (Multiplicative ℤ) V) :
    Submodule k V :=
  ⨆ j : ℤ, End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)

/-- Definitional unfolding of `weightOrbitSubspace`. -/
theorem weightOrbitSubspace_def (q_half α : kˣ) (ρ : Representation k (Multiplicative ℤ) V) :
    weightOrbitSubspace q_half α ρ =
      ⨆ j : ℤ, End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
        (weightEigenvalue q_half α j) := by unfold weightOrbitSubspace; rfl

private lemma le_comap_weightOrbitSubspace (q_half α : kˣ)
    (ρ : Representation k (Multiplicative ℤ) V) (w : Multiplicative ℤ) :
    weightOrbitSubspace q_half α ρ ≤ (weightOrbitSubspace q_half α ρ).comap (ρ w) := by
  rw [weightOrbitSubspace_def, iSup_le_iff]; intro j v hv
  rw [Submodule.mem_comap]
  refine Submodule.mem_iSup_of_mem j ?_
  rw [End.mem_eigenspace_iff] at hv ⊢
  have hcomm : ρ (Multiplicative.ofAdd (1 : ℤ)) (ρ w v) =
      ρ w (ρ (Multiplicative.ofAdd (1 : ℤ)) v) := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
  rw [hcomm, hv, map_smul]

private lemma mapsTo_weightOrbitSubspace_of_isMonodromy {q_half : kˣ} (α : kˣ)
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hN : ρ.IsMonodromy (specialScaleChar (q_half ^ 2)) N) :
    ∀ v ∈ weightOrbitSubspace q_half α ρ, N v ∈ weightOrbitSubspace q_half α ρ := by
  intro v hv
  change v ∈ (weightOrbitSubspace q_half α ρ).comap N
  have hle : weightOrbitSubspace q_half α ρ ≤ (weightOrbitSubspace q_half α ρ).comap N := by
    rw [weightOrbitSubspace_def, iSup_le_iff]; intro j u hu
    rw [Submodule.mem_comap]
    exact Submodule.mem_iSup_of_mem (j - 2) (mapsTo_weightEigenspace_of_isMonodromy hN j hu)
  exact hle hv

/-- Restriction of `ρ` to the Frobenius-invariant orbit subspace `weightOrbitSubspace`. -/
noncomputable def orbitRestrictionRep (q_half α : kˣ)
    (ρ : Representation k (Multiplicative ℤ) V) :
    Representation k (Multiplicative ℤ) (weightOrbitSubspace q_half α ρ) :=
  ρ.subrepresentation (weightOrbitSubspace q_half α ρ)
    (le_comap_weightOrbitSubspace q_half α ρ)

@[simp, grind =] theorem coe_orbitRestrictionRep_apply (q_half α : kˣ)
    (ρ : Representation k (Multiplicative ℤ) V) (w : Multiplicative ℤ)
    (v : weightOrbitSubspace q_half α ρ) :
    ((orbitRestrictionRep q_half α ρ w v : weightOrbitSubspace q_half α ρ) : V) = ρ w v := by
  simp [orbitRestrictionRep, Representation.subrepresentation_apply]

/-- Restriction of a $\chi_{q_{1/2}^2}$-monodromy operator `N` to `weightOrbitSubspace`. -/
def orbitRestrictionEndo {q_half : kˣ} (α : kˣ)
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hN : ρ.IsMonodromy (specialScaleChar (q_half ^ 2)) N) :
    End k (weightOrbitSubspace q_half α ρ) :=
  N.restrict (mapsTo_weightOrbitSubspace_of_isMonodromy α hN)

@[simp, grind =] theorem coe_orbitRestrictionEndo_apply {q_half : kˣ} (α : kˣ)
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hN : ρ.IsMonodromy (specialScaleChar (q_half ^ 2)) N)
    (v : weightOrbitSubspace q_half α ρ) :
    ((orbitRestrictionEndo α hN v : weightOrbitSubspace q_half α ρ) : V) = N v := by
  unfold orbitRestrictionEndo; rfl

/-- The orbit restriction `(orbitRestrictionRep, orbitRestrictionEndo)` inherits the
Weil–Deligne axioms from `(ρ, N)`. -/
theorem isWeilDeligne_orbitRestriction {q_half : kˣ} (α : kˣ)
    {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hWD : ρ.IsWeilDeligne (specialScaleChar (q_half ^ 2)) N) :
    (orbitRestrictionRep q_half α ρ).IsWeilDeligne (specialScaleChar (q_half ^ 2))
      (orbitRestrictionEndo α hWD.isMonodromy) := by
  rw [Representation.isWeilDeligne_iff]
  refine ⟨?_, Representation.isMonodromy_iff.mpr fun w ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hWD.isNilpotent
    refine ⟨m, LinearMap.ext fun v ↦ Subtype.ext ?_⟩
    have hpow : ∀ r : ℕ,
        (((orbitRestrictionEndo α hWD.isMonodromy ^ r) v :
          weightOrbitSubspace q_half α ρ) : V) = (N ^ r) v := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ', mul_apply_eq_comp, coe_orbitRestrictionEndo_apply, ih,
          pow_succ', mul_apply_eq_comp]
    rw [hpow m, hm, LinearMap.zero_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero]
  · apply LinearMap.ext; intro v; apply Subtype.ext
    simp [(hWD.isMonodromy).apply w v.1]

private lemma finrank_eigenspace_orbitRestrictionRep (q_half α : kˣ)
    (ρ : Representation k (Multiplicative ℤ) V) (j : ℤ) :
    Module.finrank k
        (End.eigenspace (orbitRestrictionRep q_half α ρ (Multiplicative.ofAdd (1 : ℤ)))
          (weightEigenvalue q_half α j)) =
      Module.finrank k
        (End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j)) := by
  let e : End.eigenspace (orbitRestrictionRep q_half α ρ (Multiplicative.ofAdd (1 : ℤ)))
        (weightEigenvalue q_half α j) ≃ₗ[k]
      End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half α j) :=
    { toFun := fun v ↦ ⟨v.1.1, End.mem_eigenspace_iff.mpr <| by
        have hv := congrArg Subtype.val (End.mem_eigenspace_iff.mp v.2)
        simpa using hv⟩
      invFun := fun v ↦
        ⟨⟨v.1, Submodule.mem_iSup_of_mem j v.2⟩, End.mem_eigenspace_iff.mpr <| Subtype.ext <| by
          simpa using End.mem_eigenspace_iff.mp v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact e.finrank_eq

private lemma iSupIndep_weightOrbitSubspace {κ : Type*} {q_half : kˣ}
    (hq : ¬ IsOfFinOrder q_half) (α : κ → kˣ)
    (hdisj : ∀ ⦃c₁ c₂ : κ⦄ ⦃j₁ j₂ : ℤ⦄,
      weightEigenvalue q_half (α c₁) j₁ = weightEigenvalue q_half (α c₂) j₂ → c₁ = c₂)
    (ρ : Representation k (Multiplicative ℤ) V) :
    iSupIndep fun c : κ ↦ weightOrbitSubspace q_half (α c) ρ := by
  classical
  let E : κ × ℤ → Submodule k V := fun p ↦
    End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) (weightEigenvalue q_half (α p.1) p.2)
  have hpair_inj : Function.Injective (fun p : κ × ℤ ↦ weightEigenvalue q_half (α p.1) p.2) := by
    rintro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ h
    obtain rfl : c₁ = c₂ := hdisj h
    exact Prod.ext rfl (weightEigenvalue_injective hq (α c₁) h)
  have hE_indep : iSupIndep E := by
    have hgen := (End.independent_genEigenspace (ρ (Multiplicative.ofAdd (1 : ℤ))) 1).comp
      hpair_inj
    convert hgen using 1; ext p; simp only [Function.comp_apply, End.eigenspace_def, E]
  rw [iSupIndep_def]; intro c
  rw [disjoint_iff, Submodule.eq_bot_iff]; intro x hx
  have hle : (⨆ c', ⨆ (_ : c' ≠ c), weightOrbitSubspace q_half (α c') ρ) ≤
      ⨆ p ∈ {p : κ × ℤ | p.1 ≠ c}, E p := by
    refine iSup₂_le fun c' hc' ↦ iSup_le fun j' ↦ ?_
    exact le_iSup₂_of_le (c', j') hc' le_rfl
  obtain ⟨f, hfmem, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx.1
  have haux : ∀ (s : Finset ℤ) (g : ℤ → V), (∀ j ∈ s, g j ∈ E (c, j)) →
      (∑ j ∈ s, g j) ∈ ⨆ p ∈ {p : κ × ℤ | p.1 ≠ c}, E p → ∑ j ∈ s, g j = 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _ _; simp
    | insert j s hj ih =>
      intro g hg hmem
      have hsub_mem : ∑ k ∈ s, g k ∈ ⨆ p ∈ {p : κ × ℤ | p.1 = c ∧ p.2 ∈ s}, E p :=
        Submodule.sum_mem _ fun k hk ↦
          Submodule.mem_iSup_of_mem (c, k) (Submodule.mem_iSup_of_mem ⟨rfl, hk⟩
            (hg k (Finset.mem_insert_of_mem hk)))
      have hgj_mem : g j ∈ ⨆ p ∈ ({p : κ × ℤ | p.1 ≠ c} ∪ {p | p.1 = c ∧ p.2 ∈ s}), E p := by
        have hsum_eq : g j = (∑ k ∈ insert j s, g k) - ∑ k ∈ s, g k := by
          rw [Finset.sum_insert hj, add_sub_cancel_right]
        rw [hsum_eq]
        refine Submodule.sub_mem _ ?_ ?_
        · exact (show (⨆ p ∈ {p : κ × ℤ | p.1 ≠ c}, E p) ≤ _ from
            iSup₂_le fun p hp ↦ le_iSup₂_of_le p (Or.inl hp) le_rfl) hmem
        · exact (show (⨆ p ∈ {p : κ × ℤ | p.1 = c ∧ p.2 ∈ s}, E p) ≤ _ from
            iSup₂_le fun p hp ↦ le_iSup₂_of_le p (Or.inr hp) le_rfl) hsub_mem
      have hnot : (c, j) ∉ ({p : κ × ℤ | p.1 ≠ c} ∪ {p : κ × ℤ | p.1 = c ∧ p.2 ∈ s}) := by
        rintro (h1 | ⟨_, h2⟩)
        · exact h1 rfl
        · exact hj h2
      have hgj0 : g j = 0 := by
        have hdisj_j := hE_indep.disjoint_biSup hnot
        rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj_j
        exact hdisj_j (g j) ⟨hg j (Finset.mem_insert_self j s), hgj_mem⟩
      rw [Finset.sum_insert hj, hgj0, zero_add] at hmem ⊢
      exact ih g (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)) hmem
  have hx2 : (∑ j ∈ f.support, f j) ∈
      ⨆ c', ⨆ (_ : c' ≠ c), weightOrbitSubspace q_half (α c') ρ := by
    change f.sum (fun _ xi ↦ xi) ∈ _
    rw [hfsum]; exact hx.2
  rw [← hfsum, Finsupp.sum]
  exact haux f.support (fun j ↦ f j) (fun j _ ↦ hfmem j) (hle hx2)

private noncomputable def sigmaSegmentCurryEquiv {κ : Type*} {t : κ → ℕ}
    (lengths : ∀ o : κ, Fin (t o) → ℕ) :
    (∀ o : κ, ∀ a : Fin (t o), Fin (lengths o a) → k) ≃ₗ[k]
      (∀ p : Σ o : κ, Fin (t o), Fin (lengths p.1 p.2) → k) where
  toFun f p := f p.1 p.2
  invFun g o a := g ⟨o, a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sigmaSegmentCurryEquiv_comm {κ : Type*} {t : κ → ℕ}
    (lengths : ∀ o : κ, Fin (t o) → ℕ) :
    (sigmaSegmentCurryEquiv (k := k) lengths).toLinearMap ∘ₗ
        (LinearMap.piMap fun o ↦ segmentFamilyMonodromy (k := k) (lengths o)) =
      segmentFamilyMonodromy (k := k) (fun p : Σ o : κ, Fin (t o) ↦ lengths p.1 p.2) ∘ₗ
        (sigmaSegmentCurryEquiv (k := k) lengths).toLinearMap := by
  apply LinearMap.ext; intro v; ext ⟨o, a⟩ i
  simp [sigmaSegmentCurryEquiv, segmentFamilyMonodromy_apply]

/-- **Multi-Orbit Classification and Local $L$-Factor Theorem.** Suppose $(\rho, N)$ is a
finite-dimensional Weil–Deligne representation of $\mathbb{Z}$ with respect to $\chi_{q_{1/2}^2}$
($q_{1/2}$ non-torsion) decomposing into pairwise disjoint Frobenius eigenvalue orbits
$\alpha_c q_{1/2}^{\mathbb{Z}}$ ($c \in \kappa$) on each of which the restricted representation
is weight-monodromy pure with Frobenius eigenspace dimensions matching
`segmentWeightMult (lengths c)`. Then every Jordan-chain basis of $N$ has block counts given by
the combined segment lengths, $\dim_k \mathrm{im}(N^r)$ is the sum of the per-orbit segment
monodromy ranks, $(\rho, N)$ is Weil–Deligne isomorphic to the direct product of the centered
segment families, and the inverse local $L$-factor is
$\prod_c \prod_a (1 - \alpha_c q_{1/2}^{-(\ell_c(a) - 1)} X)$. -/
theorem weilDeligne_multiOrbit_classification [FiniteDimensional k V]
    {κ : Type*} [Fintype κ] {q_half : kˣ} (hq : ¬ IsOfFinOrder q_half)
    (α : κ → kˣ)
    (hdisj : ∀ ⦃c₁ c₂ : κ⦄ ⦃j₁ j₂ : ℤ⦄,
      weightEigenvalue q_half (α c₁) j₁ = weightEigenvalue q_half (α c₂) j₂ → c₁ = c₂)
    {w₀ : κ → ℤ} {ρ : Representation k (Multiplicative ℤ) V} {N : End k V}
    (hWD : ρ.IsWeilDeligne (specialScaleChar (q_half ^ 2)) N)
    (hcover : ⨆ c : κ, weightOrbitSubspace q_half (α c) ρ = ⊤)
    (hpure : ∀ c : κ,
      IsWeightMonodromyPure q_half (α c) (w₀ c)
        (orbitRestrictionRep q_half (α c) ρ)
        (orbitRestrictionEndo (α c) hWD.isMonodromy))
    {t : κ → ℕ} (lengths : ∀ c : κ, Fin (t c) → ℕ)
    (hlen : ∀ c : κ, ∀ a : Fin (t c), 1 ≤ lengths c a)
    (hmatch : ∀ c : κ, ∀ j : ℤ,
      Module.finrank k
        (End.eigenspace (ρ (Multiplicative.ofAdd (1 : ℤ)))
          (weightEigenvalue q_half (α c) j)) =
      segmentWeightMult (lengths c) j)
    {ι : Type*} [Fintype ι] (c : N.JordanChainBasis ι) :
    (∀ L : ℕ, 1 ≤ L →
      jordanBlockCount c L = ∑ o : κ, Fintype.card {a : Fin (t o) // lengths o a = L}) ∧
      (∀ r : ℕ,
        Module.finrank k (LinearMap.range (N ^ r)) =
          ∑ o : κ, segmentMonodromyRank (lengths o) r) ∧
      (∃ e : ρ.Equiv (piRepresentation fun o ↦ centeredSegmentFamilyRep q_half (α o) (lengths o)),
        e.toIntertwiningMap.IsWeilDeligneHom N
          (LinearMap.piMap fun o ↦ segmentFamilyMonodromy (lengths o))) ∧
      Representation.weilDeligneInvLFactor ⊥ hWD.isMonodromy (Multiplicative.ofAdd (1 : ℤ)) =
        ∏ o : κ, ∏ a : Fin (t o),
          (1 - Polynomial.C ((α o * q_half ^ (-((lengths o a : ℤ) - 1)) : kˣ) : k) *
            Polynomial.X) := by
  classical
  let V_o : κ → Submodule k V := fun o ↦ weightOrbitSubspace q_half (α o) ρ
  have hInt : DirectSum.IsInternal V_o :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V_o).mpr
      ⟨iSupIndep_weightOrbitSubspace hq α hdisj ρ, hcover⟩
  let linSplit : V ≃ₗ[k] (∀ o : κ, V_o o) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap V_o) hInt).symm.trans
      (DirectSum.linearEquivFunOnFintype k κ (fun o ↦ V_o o))
  have hlinSplit_symm : ∀ f : ∀ o : κ, V_o o,
      linSplit.symm f = ∑ o : κ, (f o : V) := fun f ↦ by
    have hds : (DirectSum.linearEquivFunOnFintype k κ (fun o ↦ V_o o)).symm f =
        ∑ o : κ, DirectSum.of (fun o ↦ V_o o) o (f o) := by
      apply (DirectSum.linearEquivFunOnFintype k κ (fun o ↦ V_o o)).injective
      rw [LinearEquiv.apply_symm_apply]; apply _root_.funext; intro o
      change f o = (∑ x : κ, DirectSum.of (fun o ↦ V_o o) x (f x)) o
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single o]
      · simp [DirectSum.of_eq_same]
      · intro x _ hx; simp [DirectSum.of_eq_of_ne _ _ _ hx.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ o))
    change DirectSum.coeLinearMap V_o
      ((DirectSum.linearEquivFunOnFintype k κ (fun o ↦ V_o o)).symm f) = ∑ o : κ, (f o : V)
    rw [hds, map_sum]
    exact Finset.sum_congr rfl fun o _ ↦ DirectSum.coeLinearMap_of V_o o (f o)
  let eSplit : ρ.Equiv (piRepresentation fun o ↦ orbitRestrictionRep q_half (α o) ρ) :=
    { toLinearEquiv := linSplit
      isIntertwining' := fun w ↦ by
        apply LinearMap.ext; intro v
        apply linSplit.symm.injective
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
          linSplit.symm_apply_apply, hlinSplit_symm]
        have hback := congrArg (ρ w) (linSplit.symm_apply_apply v).symm
        rw [hlinSplit_symm, map_sum] at hback
        exact hback.trans (Finset.sum_congr rfl fun o _ ↦ rfl) }
  have heSplitWD : eSplit.toIntertwiningMap.IsWeilDeligneHom N
      (LinearMap.piMap fun o ↦ orbitRestrictionEndo (α o) hWD.isMonodromy) := by
    rw [Representation.IntertwiningMap.isWeilDeligneHom_iff]
    apply LinearMap.ext; intro v
    apply linSplit.symm.injective
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change linSplit.symm (linSplit (N v)) =
      linSplit.symm (LinearMap.piMap (fun o ↦ orbitRestrictionEndo (α o) hWD.isMonodromy)
        (linSplit v))
    rw [linSplit.symm_apply_apply, hlinSplit_symm]
    have hback := congrArg N (linSplit.symm_apply_apply v).symm
    rw [hlinSplit_symm, map_sum] at hback
    exact hback.trans (Finset.sum_congr rfl fun o _ ↦ rfl)
  have hsingle : ∀ o : κ,
      ∃ e_o : (orbitRestrictionRep q_half (α o) ρ).Equiv
          (centeredSegmentFamilyRep q_half (α o) (lengths o)),
        e_o.toIntertwiningMap.IsWeilDeligneHom (orbitRestrictionEndo (α o) hWD.isMonodromy)
          (segmentFamilyMonodromy (lengths o)) := fun o ↦ by
    have hWDo := isWeilDeligne_orbitRestriction (α o) hWD
    obtain ⟨ι_o, _, ⟨c_o⟩⟩ := End.exists_jordanChainBasis hWDo.isNilpotent
    have hmatch_o : ∀ j : ℤ,
        Module.finrank k
          (End.eigenspace (orbitRestrictionRep q_half (α o) ρ (Multiplicative.ofAdd (1 : ℤ)))
            (weightEigenvalue q_half (α o) j)) =
        segmentWeightMult (lengths o) j := fun j ↦ by
      rw [finrank_eigenspace_orbitRestrictionRep, hmatch o j]
    exact (weilDeligne_classification_of_isWeightMonodromyPure hq hWDo (hpure o)
      (lengths o) (hlen o) hmatch_o c_o).2.2.1
  choose e_o he_o using hsingle
  let eProd : (piRepresentation fun o ↦ orbitRestrictionRep q_half (α o) ρ).Equiv
      (piRepresentation fun o ↦ centeredSegmentFamilyRep q_half (α o) (lengths o)) :=
    { toLinearEquiv := LinearEquiv.piCongrRight fun o ↦ (e_o o).toLinearEquiv
      isIntertwining' := fun w ↦ by
        apply LinearMap.ext; intro v; apply _root_.funext; intro o
        exact LinearMap.congr_fun ((e_o o).isIntertwining' w) (v o) }
  have heProdWD : eProd.toIntertwiningMap.IsWeilDeligneHom
      (LinearMap.piMap fun o ↦ orbitRestrictionEndo (α o) hWD.isMonodromy)
      (LinearMap.piMap fun o ↦ segmentFamilyMonodromy (lengths o)) := by
    rw [Representation.IntertwiningMap.isWeilDeligneHom_iff]
    apply LinearMap.ext; intro v; apply _root_.funext; intro o
    exact (he_o o).apply (v o)
  let e := eSplit.trans eProd
  have heWD : e.toIntertwiningMap.IsWeilDeligneHom N
      (LinearMap.piMap fun o ↦ segmentFamilyMonodromy (lengths o)) :=
    heProdWD.comp heSplitWD
  have hL : Representation.weilDeligneInvLFactor ⊥ hWD.isMonodromy (Multiplicative.ofAdd (1 : ℤ)) =
      ∏ o : κ, ∏ a : Fin (t o),
        (1 - Polynomial.C ((α o * q_half ^ (-((lengths o a : ℤ) - 1)) : kˣ) : k) *
          Polynomial.X) := by
    have hMono : ∀ o : κ, (centeredSegmentFamilyRep (k := k) q_half (α o) (lengths o)).IsMonodromy
        (specialScaleChar (q_half ^ 2)) (segmentFamilyMonodromy (lengths o)) :=
      fun o ↦ (isWeilDeligne_centeredSegmentFamilyRep q_half (α o) (lengths o)).isMonodromy
    rw [e.weilDeligneInvLFactor_eq ⊥ hWD.isMonodromy
        (isMonodromy_piRepresentation _ _ hMono) heWD,
      weilDeligneInvLFactor_piRepresentation ⊥ hMono]
    exact Finset.prod_congr rfl fun o _ ↦
      weilDeligneInvLFactor_centeredSegmentFamilyRep q_half (α o) (lengths o) (hlen o)
  let linAll := e.toLinearEquiv.trans (sigmaSegmentCurryEquiv (k := k) lengths)
  have hcommAll : linAll.toLinearMap ∘ₗ N =
      segmentFamilyMonodromy (k := k) (fun p : Σ o : κ, Fin (t o) ↦ lengths p.1 p.2) ∘ₗ
        linAll.toLinearMap := by
    have hlinAll : linAll.toLinearMap =
        (sigmaSegmentCurryEquiv (k := k) lengths).toLinearMap ∘ₗ
          e.toIntertwiningMap.toLinearMap := rfl
    rw [hlinAll, LinearMap.comp_assoc,
      Representation.IntertwiningMap.isWeilDeligneHom_iff.mp heWD,
      ← LinearMap.comp_assoc, sigmaSegmentCurryEquiv_comm, LinearMap.comp_assoc]
  let cSegAll := segmentFamilyJordanChainBasis (k := k)
    (fun p : Σ o : κ, Fin (t o) ↦ lengths p.1 p.2) (fun p ↦ hlen p.1 p.2)
  have hwt_eq : ∀ j : ℤ,
      monodromyGradedDim N 0 j =
        monodromyGradedDim
          (segmentFamilyMonodromy (k := k) (fun p : Σ o : κ, Fin (t o) ↦ lengths p.1 p.2)) 0 j :=
    fun j ↦ monodromyGradedDim_eq_of_equiv hWD.isNilpotent linAll hcommAll 0 j
  have hrig := jordanBlockCount_eq_of_weightMult_eq c cSegAll hwt_eq
  refine ⟨fun L hL_pos ↦ ?_, fun r ↦ ?_, ⟨e, heWD⟩, hL⟩
  · rw [hrig.1 L hL_pos, jordanBlockCount_def, Fintype.card_congr
      (Equiv.subtypeEquivRight fun p ↦ by rw [segmentFamilyJordanChainBasis_len])]
    rw [Fintype.card_congr
      (show {p : Σ o : κ, Fin (t o) // lengths p.1 p.2 = L} ≃
          Σ o : κ, {a : Fin (t o) // lengths o a = L} from
        { toFun := fun ⟨⟨o, a⟩, ha⟩ ↦ ⟨o, ⟨a, ha⟩⟩
          invFun := fun ⟨o, ⟨a, ha⟩⟩ ↦ ⟨⟨o, a⟩, ha⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }),
      Fintype.card_sigma]
  · rw [hrig.2.1 r, finrank_range_segmentFamilyMonodromy_pow, segmentMonodromyRank_def,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun o _ ↦ (segmentMonodromyRank_def (lengths o) r).symm

end OrbitSubspace

end MultiOrbitDecomposition

end PaperLib.AlgebraicGeometry.IgusaLubinTate
