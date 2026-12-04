/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.ContactModuli

import PaperLib.AlgebraicGeometry.SingularityTheory.HolomorphicFlow
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Nakayama
import TauCeti.Analysis.Analytic.Inverse

/-!
# Mather–Yau and Gaffney–Hauser Contact Classification

For holomorphic function germs $f, g \in \mathcal{O}_{\mathbb{C}^n, 0} =
\mathrm{analyticGerms}\;\mathbb{C}\;0$ at the origin in $\mathbb{C}^n$, this module proves the
Mather–Yau and Gaffney–Hauser Contact Classification Theorem under standard Lean axioms, together
with local-algebra contact determination via $\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} (f)$ and
the non-isolated Gaffney–Hauser witness on $\mathbb{C}^2$.

Unlike the classical Mather–Yau theorem, which classifies *isolated* hypersurface singularities by
their finite-dimensional Tjurina algebras, Gaffney and Hauser proved that two arbitrary (possibly
non-isolated and non-reduced) holomorphic function germs $f, g \in \mathcal{O}_{\mathbb{C}^n, 0}$
are contact equivalent if and only if their contact moduli algebras
$B(f) = \mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} T_{\mathcal{K}}(f)$ and
$B(g) = \mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} T_{\mathcal{K}}(g)$ are isomorphic as
$\mathbb{C}$-algebras, where $T_{\mathcal{K}}(f) = (f) + \mathfrak{m}\, j(f)$.

## Main declarations

- `SingularityTheory.contactModuliQuotientAlgEquiv`,
  `SingularityTheory.subsingleton_contactModuliAlgebra_iff`,
  `SingularityTheory.subsingleton_quotient_span_iff`,
  `SingularityTheory.IsContactEquivalent.of_notMem_maximalIdeal`,
  `SingularityTheory.isContactEquivalent_holomorphicCoord_of_mem_notMem_sq`,
  `SingularityTheory.isContactEquivalent_of_mem_notMem_sq`,
  `SingularityTheory.bijective_algebraMap_contactModuliAlgebra_iff`,
  `SingularityTheory.finrank_contactModuliAlgebra_eq_one_iff`,
  `SingularityTheory.le_maximalIdeal_sq_of_quotient_algEquiv`,
  `SingularityTheory.mem_maximalIdeal_sq_iff_of_quotient_span_algEquiv`: complete regime
  separation across unit ($f \notin \mathfrak{m}$), smooth ($f \in \mathfrak{m} \setminus
  \mathfrak{m}^2$), and singular ($f \in \mathfrak{m}^2$) holomorphic germs.
- `SingularityTheory.isContactEquivalent_of_contactModuliIdeal_eq`,
  `SingularityTheory.isContactEquivalent_iff_exists_algEquiv_map_contactModuliIdeal`: core
  Mather–Yau / Gaffney–Hauser linear-homotopy theorem showing that equal contact moduli ideals
  $T_{\mathcal{K}}(f) = T_{\mathcal{K}}(g)$ imply contact equivalence $f \sim_{\mathcal{K}} g$ via
  Nakayama's lemma, Zariski-open determinant nonvanishing on $\mathbb{C}$, Cramer's rule, and
  Thom–Mather local holomorphic flow trivialization.
- `SingularityTheory.isContactEquivalent_iff_nonempty_contactModuliAlgebra_algEquiv`,
  `SingularityTheory.isContactEquivalent_iff_nonempty_quotient_span_algEquiv`,
  `SingularityTheory.nonempty_contactModuliAlgebra_algEquiv_iff_nonempty_quotient_span_algEquiv`:
  headline Gaffney–Hauser and local-algebra contact classification theorems.
- `SingularityTheory.tjurinaNumber_holomorphicCoord_sq_dim_two`,
  `SingularityTheory.length_contactModuliAlgebra_holomorphicCoord_sq_dim_two`,
  `SingularityTheory.nonisolated_gaffney_hauser_witness`: non-isolated witness $f = z_0^2$ and
  $g = (z_0 + z_1)^2$ in $\mathcal{O}_{\mathbb{C}^2, 0}$ with infinite Tjurina number $\tau(f) =
  \infty$, infinite-length contact moduli algebra, $f \ne g$, $B(f) \simeq_{\mathbb{C}} B(g)$,
  and $f \sim_{\mathcal{K}} g$.
-/

public section

open Filter Function Set Topology TauCeti TauCeti.analyticGerms

namespace SingularityTheory

/-! ### 1. Regime Classification: Unit, Smooth, and Singular Germs -/

section RegimeClassification

private lemma analyticAt_coord_proj {n : ℕ} (i : Fin n) :
    AnalyticAt ℂ (fun z : Fin n → ℂ ↦ z i) 0 :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt 0

private lemma maximalIdeal_zero_eq_bot :
    IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 0 → ℂ)) = ⊥ := by
  rw [maximalIdeal_eq_span_holomorphicCoord, Set.range_eq_empty, Ideal.span_empty]

/-- Canonical $\mathbb{C}$-algebra isomorphism identifying
$\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} T_{\mathcal{K}}(f)$ with `ContactModuliAlgebra f`. -/
noncomputable def contactModuliQuotientAlgEquiv {n : ℕ}
    (f : analyticGerms ℂ (0 : Fin n → ℂ)) :
    (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ contactModuliIdeal f) ≃ₐ[ℂ] ContactModuliAlgebra f :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (contactModuliIdeal f) (mkContactModuli f)
      fun _ hφ ↦ mkContactModuli_eq_zero_iff.mpr hφ)
    ⟨fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr (mkContactModuli_eq_iff.mp hxy),
     fun z ↦ by
      obtain ⟨a, rfl⟩ := mkContactModuli_surjective f z
      exact ⟨Ideal.Quotient.mk (contactModuliIdeal f) a, rfl⟩⟩

@[simp]
theorem contactModuliQuotientAlgEquiv_mk {n : ℕ}
    (f φ : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliQuotientAlgEquiv f (Ideal.Quotient.mk (contactModuliIdeal f) φ) =
      mkContactModuli f φ := by rfl

/-- The contact moduli algebra $B(f)$ is subsingleton if and only if $f \notin \mathfrak{m}$
(i.e., $f$ is a unit germ). -/
@[simp, grind =]
theorem subsingleton_contactModuliAlgebra_iff {n : ℕ}
    {f : analyticGerms ℂ (0 : Fin n → ℂ)} :
    Subsingleton (ContactModuliAlgebra f) ↔
      f ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
  rw [← (contactModuliQuotientAlgEquiv f).toEquiv.subsingleton_congr,
    Ideal.Quotient.subsingleton_iff, contactModuliIdeal_eq_top_iff,
    IsLocalRing.notMem_maximalIdeal]

/-- The hypersurface quotient algebra $\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} (f)$ is
subsingleton if and only if $f \notin \mathfrak{m}$. -/
theorem subsingleton_quotient_span_iff {n : ℕ}
    {f : analyticGerms ℂ (0 : Fin n → ℂ)} :
    Subsingleton (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {f}) ↔
      f ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) := by
  rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top,
    IsLocalRing.notMem_maximalIdeal]

/-- Any two holomorphic germs outside $\mathfrak{m}$ are contact equivalent. -/
theorem IsContactEquivalent.of_notMem_maximalIdeal {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hf : f ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (hg : g ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))) :
    IsContactEquivalent f g :=
  isContactEquivalent_of_isUnit
    (IsLocalRing.notMem_maximalIdeal.mp hf) (IsLocalRing.notMem_maximalIdeal.mp hg)

/-- Every smooth germ $f \in \mathfrak{m} \setminus \mathfrak{m}^2$ is contact equivalent to any
coordinate germ $z_i$ via the holomorphic inverse function theorem. -/
theorem isContactEquivalent_holomorphicCoord_of_mem_notMem_sq {n : ℕ}
    {f : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hf : f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (hnsq : f ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2)
    (i : Fin n) : IsContactEquivalent f (holomorphicCoord n i) := by
  classical
  have hdf_ne : germFDeriv 0 f ≠ 0 := fun h0 ↦
    hnsq (mem_maximalIdeal_sq_iff.mpr ⟨mem_maximalIdeal_iff.mp hf, h0⟩)
  have hex_j : ∃ j : Fin n, eval 0 (analyticCoordDeriv n j f) ≠ 0 := by
    by_contra! hall
    apply hdf_ne
    ext v
    rw [germFDeriv_apply_eq_sum_eval_analyticCoordDeriv]
    simp [hall]
  obtain ⟨j₀, hj₀⟩ := hex_j
  obtain ⟨F_rep, hF_an, hF_eq⟩ := exists_ofAnalyticAt f
  have hF0 : F_rep 0 = 0 := by
    have hev := mem_maximalIdeal_iff.mp hf
    rwa [← hF_eq, eval_ofAnalyticAt] at hev
  have hdf_j₀ : fderiv ℂ F_rep 0 (Pi.single j₀ 1) = eval 0 (analyticCoordDeriv n j₀ f) := by
    rw [← hF_eq, eval_analyticCoordDeriv, germFDeriv_ofAnalyticAt]
  let σ : Fin n ≃ Fin n := Equiv.swap i j₀
  let g : (Fin n → ℂ) → (Fin n → ℂ) :=
    fun x k ↦ if k = i then F_rep x else x (σ k)
  have hg_eq : g = ∑ k : Fin n, fun x : Fin n → ℂ ↦
      Pi.single k (if k = i then F_rep x else x (σ k)) := by
    ext x k; simp [g]
  have hg_an : AnalyticAt ℂ g 0 := by
    rw [hg_eq]
    refine Finset.analyticAt_sum Finset.univ fun k _ ↦
      ((ContinuousLinearMap.single ℂ (fun _ : Fin n ↦ ℂ) k).analyticAt _).comp ?_
    by_cases hk : k = i
    · simpa [hk] using hF_an
    · simpa [hk] using analyticAt_coord_proj (σ k)
  have hg0 : g 0 = 0 := by
    ext k; simp [g, hF0]
  have hL_apply (v : Fin n → ℂ) (k : Fin n) :
      fderiv ℂ g 0 v k = if k = i then fderiv ℂ F_rep 0 v else v (σ k) := by
    have hd_comp : HasFDerivAt (fun x : Fin n → ℂ ↦ g x k)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).comp (fderiv ℂ g 0)) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt.comp 0
        hg_an.differentiableAt.hasFDerivAt
    by_cases hk : k = i
    · have hd_k : HasFDerivAt (fun x : Fin n → ℂ ↦ g x k) (fderiv ℂ F_rep 0) 0 := by
        simpa [g, hk] using hF_an.differentiableAt.hasFDerivAt
      simpa [hk] using DFunLike.congr_fun (hd_comp.unique hd_k) v
    · have hfn : (fun x : Fin n → ℂ ↦ g x k) =
          ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) (σ k)) := by
        ext x; simp [g, hk]
      have hd_k : HasFDerivAt (fun x : Fin n → ℂ ↦ g x k)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) (σ k)) 0 := by
        rw [hfn]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) (σ k)).hasFDerivAt
      simpa [hk] using DFunLike.congr_fun (hd_comp.unique hd_k) v
  have hinj : Function.Injective (fderiv ℂ g 0) := by
    intro v₁ v₂ hv
    have hsub : fderiv ℂ g 0 (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    suffices h0 : v₁ - v₂ = 0 from sub_eq_zero.mp h0
    set w := v₁ - v₂
    have hw_other (k : Fin n) (hk : k ≠ j₀) : w k = 0 := by
      have hσk : σ k ≠ i := fun h ↦
        hk (σ.injective (h.trans (Equiv.swap_apply_right i j₀).symm))
      have hval := congrFun hsub (σ k)
      rw [hL_apply] at hval
      simp only [hσk, ↓reduceIte, Pi.zero_apply, σ, Equiv.swap_apply_self] at hval
      exact hval
    have hw_eq : w = w j₀ • Pi.single j₀ 1 := by
      ext k
      by_cases hk : k = j₀
      · subst hk; simp
      · simp [hk, hw_other k hk]
    have hval_i := congrFun hsub i
    rw [hL_apply] at hval_i
    simp only [↓reduceIte, Pi.zero_apply] at hval_i
    have hval_i' : fderiv ℂ F_rep 0 (w j₀ • Pi.single j₀ 1) = 0 := hw_eq ▸ hval_i
    rw [map_smul, hdf_j₀, smul_eq_mul, mul_eq_zero] at hval_i'
    have hwj₀ : w j₀ = 0 := hval_i'.resolve_right hj₀
    rw [hw_eq, hwj₀, zero_smul]
  have hsurj : Function.Surjective (fderiv ℂ g 0) :=
    LinearMap.surjective_of_injective (f := (fderiv ℂ g 0).toLinearMap) hinj
  let eL : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℂ g 0)
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have heL : fderiv ℂ g 0 = (eL : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    (ContinuousLinearEquiv.coe_ofBijective _ _ _).symm
  obtain ⟨Θ, hΘ_coe, h0, -, hΘ_an, hΘsymm⟩ :=
    hg_an.exists_openPartialHomeomorph heL univ_mem
  have hΘ0 : Θ 0 = 0 := by rw [hΘ_coe, hg0]
  have hΘ_on : AnalyticOnNhd ℂ Θ Θ.source := hΘ_coe.symm ▸ hΘ_an
  refine IsContactEquivalent.symm ((isContactEquivalent_def (holomorphicCoord n i) f).mpr ?_)
  refine ⟨Θ, h0, hΘ0, hΘ_on, hΘsymm, 1, ?_⟩
  rw [Units.val_one, one_mul, pullbackAlgHom_apply,
    ← ofAnalyticAt_proj i (analyticAt_coord_proj i), pullback_ofAnalyticAt, ← hF_eq]
  refine (ofAnalyticAt_congr ?_).symm
  filter_upwards [Θ.open_source.mem_nhds h0] with x _
  simp [Function.comp_apply, hΘ_coe, g]

/-- Any two smooth germs $f, g \in \mathfrak{m} \setminus \mathfrak{m}^2$ are contact
equivalent. -/
theorem isContactEquivalent_of_mem_notMem_sq {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hf : f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (hnsq : f ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2)
    (hg : g ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (hgsq : g ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2) :
    IsContactEquivalent f g := by
  cases n with
  | zero =>
    rw [maximalIdeal_zero_eq_bot] at hf hnsq
    rw [(Submodule.mem_bot _).mp hf] at hnsq
    exact False.elim (hnsq (zero_mem _))
  | succ m =>
    exact (isContactEquivalent_holomorphicCoord_of_mem_notMem_sq hf hnsq 0).trans
      (isContactEquivalent_holomorphicCoord_of_mem_notMem_sq hg hgsq 0).symm

/-- For $n \ge 1$, the canonical scalar map $\mathbb{C} \to B(f)$ is bijective if and only if
$f \in \mathfrak{m} \setminus \mathfrak{m}^2$. -/
theorem bijective_algebraMap_contactModuliAlgebra_iff {n : ℕ} (hn : 0 < n)
    {f : analyticGerms ℂ (0 : Fin n → ℂ)} :
    Function.Bijective (algebraMap ℂ (ContactModuliAlgebra f)) ↔
      f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ∧
        f ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2 := by
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ?_, fun ⟨hf, hnsq⟩ ↦ ?_⟩
  · have hf : f ∈ 𝔪 := by
      by_contra hnm
      have : Subsingleton (ContactModuliAlgebra f) :=
        subsingleton_contactModuliAlgebra_iff.mpr hnm
      exact zero_ne_one (hinj (Subsingleton.elim _ _))
    refine ⟨hf, fun hsq ↦ ?_⟩
    have hle := contactModuliIdeal_le_maximalIdeal_sq_of_mem_sq hsq
    let z₀ := holomorphicCoord n ⟨0, hn⟩
    obtain ⟨c, hc⟩ := hsurj (mkContactModuli f z₀)
    have hmem : algebraMap ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) c - z₀ ∈ 𝔪 ^ 2 := by
      refine hle (mkContactModuli_eq_iff.mp ?_)
      simpa using hc
    have hmem_m : algebraMap ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) c - z₀ ∈ 𝔪 :=
      Ideal.pow_le_self (by decide) hmem
    have hc0 : c = 0 := by
      have hev := mem_maximalIdeal_iff.mp hmem_m
      rw [map_sub, AlgHom.commutes, eval_holomorphicCoord, sub_zero] at hev
      exact hev
    rw [hc0, map_zero, zero_sub, neg_mem_iff] at hmem
    exact holomorphicCoord_notMem_maximalIdeal_sq n ⟨0, hn⟩ hmem
  · have hK : contactModuliIdeal f = 𝔪 :=
      contactModuliIdeal_eq_maximalIdeal_of_mem_notMem_sq hf hnsq
    have : Nontrivial (ContactModuliAlgebra f) := by
      rw [← not_subsingleton_iff_nontrivial, subsingleton_contactModuliAlgebra_iff]
      exact not_not.mpr hf
    refine ⟨RingHom.injective (algebraMap ℂ (ContactModuliAlgebra f)), fun x ↦ ?_⟩
    obtain ⟨φ, rfl⟩ := mkContactModuli_surjective f x
    refine ⟨eval 0 φ, ?_⟩
    have hsub : algebraMap ℂ (analyticGerms ℂ (0 : Fin n → ℂ)) (eval 0 φ) - φ ∈
        contactModuliIdeal f := by
      rw [hK, mem_maximalIdeal_iff, map_sub, AlgHom.commutes]
      exact sub_self _
    simpa using mkContactModuli_eq_iff.mpr hsub

/-- For $n \ge 1$, $\dim_{\mathbb{C}} B(f) = 1$ if and only if
$f \in \mathfrak{m} \setminus \mathfrak{m}^2$. -/
theorem finrank_contactModuliAlgebra_eq_one_iff {n : ℕ} (hn : 0 < n)
    {f : analyticGerms ℂ (0 : Fin n → ℂ)} :
    Module.finrank ℂ (ContactModuliAlgebra f) = 1 ↔
      f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ∧
        f ∉ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2 := by
  rw [← bijective_algebraMap_contactModuliAlgebra_iff hn]
  refine ⟨fun h1 ↦ ?_, fun hbij ↦ ?_⟩
  · have : Module.Finite ℂ (ContactModuliAlgebra f) := by
      by_contra hnf
      exact one_ne_zero (h1.symm.trans (Module.finrank_of_not_finite hnf))
    have : Nontrivial (ContactModuliAlgebra f) := by
      by_contra hns
      rw [not_nontrivial_iff_subsingleton] at hns
      exact one_ne_zero (h1.symm.trans Module.finrank_zero_of_subsingleton)
    have hinj : Function.Injective (Algebra.linearMap ℂ (ContactModuliAlgebra f)) :=
      RingHom.injective (algebraMap ℂ (ContactModuliAlgebra f))
    have hrng : LinearMap.range (Algebra.linearMap ℂ (ContactModuliAlgebra f)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, h1]
    exact ⟨hinj, LinearMap.range_eq_top.mp hrng⟩
  · exact (LinearEquiv.ofBijective (Algebra.linearMap ℂ (ContactModuliAlgebra f))
      hbij).finrank_eq.symm.trans (Module.finrank_self ℂ)

/-- If $I_0 \subseteq \mathfrak{m}$, $I_1 \subseteq \mathfrak{m}^2$, and
$\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} I_0 \simeq_{\mathbb{C}}
\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} I_1$, then $I_0 \subseteq \mathfrak{m}^2$. -/
theorem le_maximalIdeal_sq_of_quotient_algEquiv {n : ℕ}
    {I₀ I₁ : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))}
    (hI₀ : I₀ ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)))
    (hI₁ : I₁ ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2)
    (e : (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ I₀) ≃ₐ[ℂ]
      (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ I₁)) :
    I₀ ≤ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2 := by
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
  have hI₁_m : I₁ ≤ 𝔪 := hI₁.trans (Ideal.pow_le_self (by decide))
  obtain ⟨Ψ, hΨ_comm, hΨ_map⟩ := exists_algHom_of_quotient_algHom hI₀ hI₁_m e.toAlgHom
  obtain ⟨Ψ', hΨ'_comm, -⟩ := exists_algHom_of_quotient_algHom hI₁_m hI₀ e.symm.toAlgHom
  obtain ⟨g, hg, hg0, hΨg⟩ := exists_pullbackAlgHom_of_algHom Ψ
  obtain ⟨h, hh, hh0, hΨ'h⟩ := exists_pullbackAlgHom_of_algHom Ψ'
  have hsq (i : Fin n) :
      pullbackAlgHom g hg hg0 (pullbackAlgHom h hh hh0 (holomorphicCoord n i)) -
        holomorphicCoord n i ∈ 𝔪 ^ 2 := by
    refine hI₁ ?_
    rw [← hΨg, ← hΨ'h, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, hΨ_comm, hΨ'_comm]
    simp
  have hgh_id : (fderiv ℂ h 0).comp (fderiv ℂ g 0) = ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
    apply ContinuousLinearMap.ext; intro v; ext i
    have hdf := (mem_maximalIdeal_sq_iff.mp (hsq i)).2
    rw [map_sub, sub_eq_zero, germFDeriv_holomorphicCoord, pullbackAlgHom_apply,
      pullbackAlgHom_apply, ← ofAnalyticAt_proj i (analyticAt_coord_proj i),
      pullback_ofAnalyticAt, pullback_ofAnalyticAt, germFDeriv_ofAnalyticAt,
      Function.comp_assoc] at hdf
    have hd1 : HasFDerivAt (fun z : Fin n → ℂ ↦ z i) (ContinuousLinearMap.proj i) (h (g 0)) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).hasFDerivAt
    have hd2 : HasFDerivAt h (fderiv ℂ h 0) (g 0) := by
      rw [hg0]; exact hh.differentiableAt.hasFDerivAt
    rw [(hd1.comp 0 (hd2.comp 0 hg.differentiableAt.hasFDerivAt)).fderiv] at hdf
    exact DFunLike.congr_fun hdf v
  have hinj : Function.Injective (fderiv ℂ g 0) := fun v₁ v₂ hv ↦ by
    have h := congrArg (fderiv ℂ h 0) hv
    simpa using (DFunLike.congr_fun hgh_id v₁).symm.trans
      (h.trans (DFunLike.congr_fun hgh_id v₂))
  have hsurj : Function.Surjective (fderiv ℂ g 0) :=
    LinearMap.surjective_of_injective (f := (fderiv ℂ g 0).toLinearMap) hinj
  let eL : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℂ g 0)
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have heL : fderiv ℂ g 0 = (eL : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
    (ContinuousLinearEquiv.coe_ofBijective _ _ _).symm
  obtain ⟨Θ, hΘ_coe, h0, -, hΘ_an, hΘsymm⟩ :=
    hg.exists_openPartialHomeomorph heL univ_mem
  have hΘ0 : Θ 0 = 0 := by rw [hΘ_coe, hg0]
  have hΘ_at : AnalyticAt ℂ Θ 0 := (hΘ_coe.symm ▸ hΘ_an) 0 h0
  have hΘs_at : AnalyticAt ℂ Θ.symm 0 := hΘsymm 0 (hΘ0 ▸ Θ.map_source h0)
  have hleft : Θ.symm ∘ Θ =ᶠ[𝓝 (0 : Fin n → ℂ)] id := by
    filter_upwards [Θ.open_source.mem_nhds h0] with x hx using Θ.left_inv hx
  have hright : Θ ∘ Θ.symm =ᶠ[𝓝 (0 : Fin n → ℂ)] id := by
    filter_upwards [Θ.open_target.mem_nhds (hΘ0 ▸ Θ.map_source h0)] with y hy using Θ.right_inv hy
  let eqv := equivOfInverse Θ Θ.symm hΘ_at hΘs_at hΘ0 hleft hright
  have hΨ_coe : ⇑Ψ = ⇑eqv := funext fun ψ ↦ by
    rw [hΨg, pullbackAlgHom_apply, equivOfInverse_apply]
    exact DFunLike.congr_fun
      (pullback_congr hg hΘ_at hg0 hΘ0 (.of_forall (congrFun hΘ_coe.symm))) ψ
  let Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ) :=
    AlgEquiv.ofBijective Ψ (hΨ_coe ▸ eqv.bijective)
  intro φ hφ
  have hΦφ : Φ φ ∈ 𝔪 ^ 2 := hI₁ (hΨ_map (Ideal.mem_map_of_mem Ψ.toRingHom hφ))
  have hsymm_pow : ∀ ψ ∈ 𝔪 ^ 2, Φ.symm ψ ∈ 𝔪 ^ 2 := fun ψ hψ ↦ by
    rw [sq] at hψ ⊢
    refine Submodule.mul_induction_on hψ (fun a ha b hb ↦ ?_) (fun _ _ hx hy ↦ ?_)
    · rw [map_mul]
      exact Ideal.mul_mem_mul
        ((algHom_mem_maximalIdeal_iff Φ.symm.toAlgHom a).mpr ha)
        ((algHom_mem_maximalIdeal_iff Φ.symm.toAlgHom b).mpr hb)
    · rw [map_add]; exact add_mem hx hy
  simpa using hsymm_pow (Φ φ) hΦφ

/-- Any $\mathbb{C}$-algebra isomorphism between hypersurface quotients
$\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} (f)$ and
$\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} (g)$ preserves membership in $\mathfrak{m}^2$. -/
theorem mem_maximalIdeal_sq_iff_of_quotient_span_algEquiv {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (e : (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {f}) ≃ₐ[ℂ]
      (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {g})) :
    f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2 ↔
      g ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) ^ 2 := by
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
  by_cases hf : f ∈ 𝔪
  · have hg : g ∈ 𝔪 := by
      by_contra hng
      have : Subsingleton (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {g}) :=
        subsingleton_quotient_span_iff.mpr hng
      have : Subsingleton (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {f}) :=
        e.toEquiv.subsingleton
      exact subsingleton_quotient_span_iff.mp inferInstance hf
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.span_singleton_le_iff_mem]
    exact ⟨fun hfsq ↦ le_maximalIdeal_sq_of_quotient_algEquiv
        ((Ideal.span_singleton_le_iff_mem 𝔪).mpr hg) hfsq e.symm,
      fun hgsq ↦ le_maximalIdeal_sq_of_quotient_algEquiv
        ((Ideal.span_singleton_le_iff_mem 𝔪).mpr hf) hgsq e⟩
  · have hg : g ∉ 𝔪 := by
      have : Subsingleton (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {f}) :=
        subsingleton_quotient_span_iff.mpr hf
      have : Subsingleton (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {g}) :=
        e.symm.toEquiv.subsingleton
      exact subsingleton_quotient_span_iff.mp inferInstance
    exact ⟨fun hfsq ↦ False.elim (hf (Ideal.pow_le_self (by decide) hfsq)),
      fun hgsq ↦ False.elim (hg (Ideal.pow_le_self (by decide) hgsq))⟩

end RegimeClassification

/-! ### 2. Homotopy Trivialization for Equal Contact Moduli Ideals -/

section EqualContactModuliHomotopy

private noncomputable def contactModuliOp (n : ℕ) (α : Fin (n * n + 1)) :
    analyticGerms ℂ (0 : Fin n → ℂ) →ₗ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ) :=
  Fin.cases LinearMap.id
    (fun m ↦
      (LinearMap.mulLeft ℂ (holomorphicCoord n (finProdFinEquiv.symm m).1)).comp
        (analyticCoordDeriv n (finProdFinEquiv.symm m).2).toLinearMap)
    α

private lemma contactModuliOp_zero (n : ℕ) (h : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliOp n 0 h = h := rfl

private lemma contactModuliOp_succ (n : ℕ) (m : Fin (n * n))
    (h : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliOp n m.succ h =
      holomorphicCoord n (finProdFinEquiv.symm m).1 *
        analyticCoordDeriv n (finProdFinEquiv.symm m).2 h := rfl

private lemma contactModuliIdeal_eq_span_contactModuliOp {n : ℕ}
    (h : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliIdeal h =
      Ideal.span (Set.range fun α : Fin (n * n + 1) ↦ contactModuliOp n α h) := by
  rw [contactModuliIdeal_eq_span_insert]
  congr 1
  ext φ
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨i, j, rfl⟩)
    · exact ⟨0, rfl⟩
    · refine ⟨(finProdFinEquiv (i, j)).succ, ?_⟩
      simp [contactModuliOp_succ]
  · rintro ⟨α, rfl⟩
    rcases Fin.eq_zero_or_eq_succ α with rfl | ⟨m, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(finProdFinEquiv.symm m).1, (finProdFinEquiv.symm m).2, rfl⟩

private lemma contactModuliOp_mem_contactModuliIdeal {n : ℕ} (α : Fin (n * n + 1))
    (h : analyticGerms ℂ (0 : Fin n → ℂ)) :
    contactModuliOp n α h ∈ contactModuliIdeal h := by
  rw [contactModuliIdeal_eq_span_contactModuliOp]
  exact Ideal.subset_span ⟨α, rfl⟩

private lemma nakayama_span_eq_of_le_sup_mul {n : ℕ}
    {J K : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))} (hJK : J ≤ K)
    (hsup : K ≤ J ⊔ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) * K) :
    J = K := by
  let R := analyticGerms ℂ (0 : Fin n → ℂ)
  let 𝔪 := IsLocalRing.maximalIdeal R
  let Jsub : Submodule R R := J
  let Ksub : Submodule R R := K
  let N : Submodule R (R ⧸ Jsub) := Ksub.map (Submodule.mkQ Jsub)
  have hFG : N.FG := (IsNoetherian.noetherian Ksub).map (Submodule.mkQ Jsub)
  have hIN : N ≤ 𝔪 • N := by
    rintro _ ⟨x, hxK, rfl⟩
    obtain ⟨a, haJ, b, hbMK, rfl⟩ := Submodule.mem_sup.mp (hsup hxK)
    have hmk_a : Submodule.mkQ Jsub a = 0 := (Submodule.Quotient.mk_eq_zero Jsub).mpr haJ
    rw [map_add, hmk_a, zero_add, ← Submodule.map_smul'']
    refine ⟨b, ?_, rfl⟩
    rwa [Ideal.smul_eq_mul]
  have hjac : 𝔪 ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot]
    exact IsLocalRing.maximalIdeal_le_jacobson ⊥
  have hbot : N = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 N hFG hIN hjac
  refine le_antisymm hJK fun x hxK ↦ ?_
  have hxN : Submodule.mkQ Jsub x ∈ N := ⟨x, hxK, rfl⟩
  rw [hbot, Submodule.mem_bot] at hxN
  exact (Submodule.Quotient.mk_eq_zero Jsub).mp hxN

private noncomputable def modMaxMulQuot {n : ℕ}
    (K : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))) :
    analyticGerms ℂ (0 : Fin n → ℂ) →ₗ[ℂ]
      (analyticGerms ℂ (0 : Fin n → ℂ) ⧸
        (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) * K)) :=
  (Ideal.Quotient.mkₐ ℂ
    (IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) * K)).toLinearMap

private lemma modMaxMulQuot_eq_zero_iff {n : ℕ}
    {K : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))}
    {φ : analyticGerms ℂ (0 : Fin n → ℂ)} :
    modMaxMulQuot K φ = 0 ↔
      φ ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) * K :=
  Ideal.Quotient.eq_zero_iff_mem

private lemma span_modMaxMulQuot_contactModuliOp_eq {n : ℕ}
    {h : analyticGerms ℂ (0 : Fin n → ℂ)}
    {K : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))} (hh : contactModuliIdeal h = K) :
    Submodule.span ℂ (Set.range fun α : Fin (n * n + 1) ↦
      modMaxMulQuot K (contactModuliOp n α h)) =
      (K.restrictScalars ℂ).map (modMaxMulQuot K) := by
  let R := analyticGerms ℂ (0 : Fin n → ℂ)
  let 𝔪 := IsLocalRing.maximalIdeal R
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, rfl⟩
    exact ⟨contactModuliOp n α h, hh ▸ contactModuliOp_mem_contactModuliIdeal α h, rfl⟩
  · rintro _ ⟨x, hxK, rfl⟩
    have hx_span :
        x ∈ Ideal.span (Set.range fun α : Fin (n * n + 1) ↦ contactModuliOp n α h) := by
      rwa [← contactModuliIdeal_eq_span_contactModuliOp, hh]
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) (fun r u huK hu ↦ ?_) hx_span
    · obtain ⟨α, rfl⟩ := hy; exact Submodule.subset_span ⟨α, rfl⟩
    · have hu_mem : u ∈ K := by rwa [← hh, contactModuliIdeal_eq_span_contactModuliOp]
      have hm : r - algebraMap ℂ R (eval 0 r) ∈ 𝔪 := by
        rw [mem_maximalIdeal_iff, map_sub, AlgHom.commutes]; exact sub_self _
      have hzero : modMaxMulQuot K ((r - algebraMap ℂ R (eval 0 r)) * u) = 0 :=
        modMaxMulQuot_eq_zero_iff.mpr (Ideal.mul_mem_mul hm hu_mem)
      have hdecomp : r • u = (eval 0 r) • u + (r - algebraMap ℂ R (eval 0 r)) * u := by
        rw [smul_eq_mul, Algebra.smul_def]; ring
      rw [hdecomp, map_add, map_smul, hzero, add_zero]
      exact Submodule.smul_mem _ _ hu

private lemma span_eq_of_le_span_modMaxMulQuot {n : ℕ}
    {K : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))} {κ : Type*}
    {u : κ → analyticGerms ℂ (0 : Fin n → ℂ)} (hu : ∀ k, u k ∈ K)
    (hsp : (K.restrictScalars ℂ).map (modMaxMulQuot K) ≤
      Submodule.span ℂ (Set.range fun k ↦ modMaxMulQuot K (u k))) :
    Ideal.span (Set.range u) = K := by
  refine nakayama_span_eq_of_le_sup_mul (Ideal.span_le.mpr (Set.range_subset_iff.mpr hu)) ?_
  intro x hxK
  have hqx : modMaxMulQuot K x ∈ (Submodule.span ℂ (Set.range u)).map (modMaxMulQuot K) := by
    rw [LinearMap.map_span, ← Set.range_comp]; exact hsp ⟨x, hxK, rfl⟩
  obtain ⟨w, hw, hw_eq⟩ := hqx
  have hwJ : w ∈ Ideal.span (Set.range u) :=
    (Submodule.span_le (p := (Ideal.span (Set.range u)).restrictScalars ℂ)).mpr
      Ideal.subset_span hw
  have hdiff : x - w ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ)) * K := by
    rw [← modMaxMulQuot_eq_zero_iff, map_sub, hw_eq, sub_self]
  rw [show x = w + (x - w) by ring]
  exact add_mem (Submodule.mem_sup_left hwJ) (Submodule.mem_sup_right hdiff)

private lemma exists_fintype_basis_contactModuliOp {n : ℕ}
    {h : analyticGerms ℂ (0 : Fin n → ℂ)}
    {K : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))} (hh : contactModuliIdeal h = K) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (idx : κ → Fin (n * n + 1)),
      Nonempty (Module.Basis κ ℂ ↥((K.restrictScalars ℂ).map (modMaxMulQuot K))) ∧
      ∃ b : Module.Basis κ ℂ ↥((K.restrictScalars ℂ).map (modMaxMulQuot K)),
        ∀ k : κ, (b k : _) = modMaxMulQuot K (contactModuliOp n (idx k) h) := by
  classical
  let W := (K.restrictScalars ℂ).map (modMaxMulQuot K)
  let S := Set.range fun α : Fin (n * n + 1) ↦ modMaxMulQuot K (contactModuliOp n α h)
  have hSW : Submodule.span ℂ S = W := span_modMaxMulQuot_contactModuliOp_eq hh
  obtain ⟨B, hBS, hspanB, hliB⟩ := exists_linearIndependent ℂ S
  have hB_fin : B.Finite := (Set.finite_range _).subset hBS
  let κ := ↥hB_fin.toFinset
  choose idx hidx using fun k : κ ↦ hBS (hB_fin.mem_toFinset.mp k.2)
  let v (k : κ) : ↥W :=
    ⟨modMaxMulQuot K (contactModuliOp n (idx k) h),
      ⟨contactModuliOp n (idx k) h, hh ▸ contactModuliOp_mem_contactModuliIdeal (idx k) h, rfl⟩⟩
  let eB : κ ≃ B :=
    { toFun := fun k ↦ ⟨k.1, hB_fin.mem_toFinset.mp k.2⟩
      invFun := fun x ↦ ⟨x.1, hB_fin.mem_toFinset.mpr x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hli_v : LinearIndependent ℂ v := by
    have hcomp : W.subtype ∘ v = Subtype.val ∘ eB := funext hidx
    exact LinearIndependent.of_comp W.subtype (hcomp.symm ▸ hliB.comp eB eB.injective)
  have hsp_v : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨y, hyW⟩ -
    have hyB : y ∈ Submodule.span ℂ B := by rwa [hspanB, hSW]
    have hB_eq : B = W.subtype '' Set.range v := by
      rw [← Set.range_comp]; ext z
      refine ⟨fun hz ↦ ⟨⟨z, hB_fin.mem_toFinset.mpr hz⟩, hidx _⟩, ?_⟩
      rintro ⟨k, rfl⟩
      simpa [Function.comp_apply, v, hidx k] using hB_fin.mem_toFinset.mp k.2
    rw [hB_eq, ← LinearMap.map_span] at hyB
    obtain ⟨w, hw, hwy⟩ := hyB
    exact (Subtype.ext hwy : w = ⟨y, hyW⟩) ▸ hw
  let b := Module.Basis.mk hli_v hsp_v
  exact ⟨κ, inferInstance, inferInstance, idx, ⟨b⟩, b, fun k ↦ by simp [b, v]⟩

private lemma finite_not_top_le_span_add_smul {W : Type*} [AddCommGroup W] [Module ℂ W]
    {κ : Type*} [Finite κ] (b : Module.Basis κ ℂ W) (δ : κ → W) :
    {s : ℂ | ¬ (⊤ : Submodule ℂ W) ≤
      Submodule.span ℂ (Set.range fun k ↦ b k + s • δ k)}.Finite := by
  classical
  cases nonempty_fintype κ
  let M_poly : Matrix κ κ (Polynomial ℂ) := Matrix.of fun k ℓ ↦
    Polynomial.C (b.repr (b k) ℓ) + Polynomial.X * Polynomial.C (b.repr (δ k) ℓ)
  let P : Polynomial ℂ := M_poly.det
  have hM0 : (Polynomial.evalRingHom 0).mapMatrix M_poly = 1 := by
    ext k ℓ
    by_cases hkℓ : k = ℓ <;> simp [M_poly, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.one_apply, Finsupp.single_apply, hkℓ]
  have hP0 : P.eval 0 = 1 := by
    change (Polynomial.evalRingHom 0) M_poly.det = 1
    rw [RingHom.map_det, hM0, Matrix.det_one]
  have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.eval_zero] at hP0; exact zero_ne_one hP0
  refine (Polynomial.finite_setOfPred_isRoot hP_ne).subset fun s hs ↦ ?_
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
  by_contra hns; apply hs
  let A_s : Matrix κ κ ℂ := (Polynomial.evalRingHom s).mapMatrix M_poly
  have hdet_ne : A_s.det ≠ 0 := by
    rwa [← (RingHom.map_det (Polynomial.evalRingHom s) M_poly : P.eval s = A_s.det)]
  let w_s (k : κ) : W := b k + s • δ k
  have hrepr (k ℓ : κ) : b.repr (w_s k) ℓ = A_s k ℓ := by
    simp [w_s, A_s, M_poly, RingHom.mapMatrix_apply, Matrix.map_apply, mul_comm s]
  have hbm_mem (m : κ) : b m ∈ Submodule.span ℂ (Set.range w_s) := by
    have hinv_id : ∑ k : κ, ((A_s.det)⁻¹ * A_s.adjugate m k) • w_s k = b m := by
      have hexp (k : κ) : w_s k = ∑ ℓ : κ, A_s k ℓ • b ℓ := by
        simpa [hrepr k] using (b.sum_repr (w_s k)).symm
      simp_rw [hexp, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have hrow (ℓ : κ) :
          ∑ k : κ, (A_s.det)⁻¹ * A_s.adjugate m k * A_s k ℓ = if m = ℓ then 1 else 0 := by
        have hadj := congrArg (fun M : Matrix κ κ ℂ ↦ M m ℓ) A_s.adjugate_mul
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hadj
        calc
          ∑ k : κ, (A_s.det)⁻¹ * A_s.adjugate m k * A_s k ℓ
              = (A_s.det)⁻¹ * ∑ k : κ, A_s.adjugate m k * A_s k ℓ := by
                rw [Finset.mul_sum]; simp_rw [mul_assoc]
          _ = (A_s.det)⁻¹ * (A_s.det * if m = ℓ then 1 else 0) := by rw [hadj]
          _ = if m = ℓ then 1 else 0 := by rw [← mul_assoc, inv_mul_cancel₀ hdet_ne, one_mul]
      simp_rw [← Finset.sum_smul, hrow]; simp
    rw [← hinv_id]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [← b.span_eq]; exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hbm_mem)

private lemma finite_contactModuliIdeal_ne {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hK : contactModuliIdeal f = contactModuliIdeal g) :
    {s : ℂ | contactModuliIdeal ((1 - s) • f + s • g) ≠ contactModuliIdeal f}.Finite := by
  classical
  let K := contactModuliIdeal f
  have mem_K_of_g {x : analyticGerms ℂ (0 : Fin n → ℂ)} (hx : x ∈ contactModuliIdeal g) :
      x ∈ K := by change x ∈ contactModuliIdeal f; rwa [hK]
  let F (s : ℂ) : analyticGerms ℂ (0 : Fin n → ℂ) := (1 - s) • f + s • g
  have hFs_op (s : ℂ) (α : Fin (n * n + 1)) : contactModuliOp n α (F s) ∈ K := by
    dsimp only [F]; rw [map_add, map_smul, map_smul]
    exact add_mem (Submodule.smul_mem _ _ (contactModuliOp_mem_contactModuliIdeal α f))
      (Submodule.smul_mem _ _ (mem_K_of_g (contactModuliOp_mem_contactModuliIdeal α g)))
  have hFs_le (s : ℂ) : contactModuliIdeal (F s) ≤ K := by
    rw [contactModuliIdeal_eq_span_contactModuliOp]
    exact Ideal.span_le.mpr (Set.range_subset_iff.mpr (hFs_op s))
  obtain ⟨κ, _, _, idx, -, b, hb⟩ := exists_fintype_basis_contactModuliOp (K := K) rfl
  let W := (K.restrictScalars ℂ).map (modMaxMulQuot K)
  have hgf_mem (k : κ) : contactModuliOp n (idx k) (g - f) ∈ K := by
    rw [map_sub]
    exact sub_mem (mem_K_of_g (contactModuliOp_mem_contactModuliIdeal (idx k) g))
      (contactModuliOp_mem_contactModuliIdeal (idx k) f)
  let δ_vec (k : κ) : ↥W :=
    ⟨modMaxMulQuot K (contactModuliOp n (idx k) (g - f)),
      ⟨contactModuliOp n (idx k) (g - f), hgf_mem k, rfl⟩⟩
  refine (finite_not_top_le_span_add_smul b δ_vec).subset fun s hs htop ↦ hs ?_
  refine le_antisymm (hFs_le s) ?_
  let w_s (k : κ) : ↥W :=
    ⟨modMaxMulQuot K (contactModuliOp n (idx k) (F s)),
      ⟨contactModuliOp n (idx k) (F s), hFs_op s (idx k), rfl⟩⟩
  have hw_eq : w_s = fun k ↦ b k + s • δ_vec k := funext fun k ↦ Subtype.ext <| by
    change modMaxMulQuot K (contactModuliOp n (idx k) ((1 - s) • f + s • g)) =
      (b k : _) + s • modMaxMulQuot K (contactModuliOp n (idx k) (g - f))
    rw [hb k, show (1 - s) • f + s • g = f + s • (g - f) by
      rw [sub_smul, one_smul, smul_sub]; abel, map_add, map_smul, map_add, map_smul]
  have htop_ws : (⊤ : Submodule ℂ ↥W) ≤ Submodule.span ℂ (Set.range w_s) := hw_eq ▸ htop
  have hsp_W : W ≤ Submodule.span ℂ
      (Set.range fun k ↦ modMaxMulQuot K (contactModuliOp n (idx k) (F s))) := by
    rintro y hyW
    have hmem : (⟨y, hyW⟩ : ↥W) ∈ Submodule.span ℂ (Set.range w_s) := htop_ws trivial
    have hmap := LinearMap.map_span W.subtype (Set.range w_s)
    rw [← Set.range_comp] at hmap
    exact hmap ▸ ⟨⟨y, hyW⟩, hmem, rfl⟩
  have hspan_K := span_eq_of_le_span_modMaxMulQuot (fun k ↦ hFs_op s (idx k)) hsp_W
  change K ≤ contactModuliIdeal (F s); rw [← hspan_K]
  exact Ideal.span_le.mpr (Set.range_subset_iff.mpr fun k ↦
    contactModuliOp_mem_contactModuliIdeal (idx k) (F s))

private lemma cramer_sum_mul_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℂ) (hA : A.det ≠ 0) (B U : κ → ℂ) :
    (∑ k : κ, (A.det⁻¹ * ∑ ℓ : κ, B ℓ * A.adjugate ℓ k) * ∑ m : κ, A k m * U m) =
      ∑ ℓ : κ, B ℓ * U ℓ := by
  have expand (k : κ) :
      (A.det⁻¹ * ∑ ℓ : κ, B ℓ * A.adjugate ℓ k) * (∑ m : κ, A k m * U m) =
        ∑ ℓ : κ, ∑ m : κ, B ℓ * U m * (A.det⁻¹ * (A.adjugate ℓ k * A k m)) := by
    rw [Finset.mul_sum (s := Finset.univ) (a := A.det⁻¹), Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [expand]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner (m : κ) :
      ∑ k : κ, B ℓ * U m * (A.det⁻¹ * (A.adjugate ℓ k * A k m)) =
        if ℓ = m then B ℓ * U m else 0 := by
    have hadj := congrArg (fun N : Matrix κ κ ℂ ↦ N ℓ m) A.adjugate_mul
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hadj
    calc
      ∑ k : κ, B ℓ * U m * (A.det⁻¹ * (A.adjugate ℓ k * A k m))
          = B ℓ * U m * (A.det⁻¹ * ∑ k : κ, A.adjugate ℓ k * A k m) := by
            rw [Finset.mul_sum, Finset.mul_sum]
      _ = B ℓ * U m * (A.det⁻¹ * (A.det * if ℓ = m then 1 else 0)) := by rw [hadj]
      _ = if ℓ = m then B ℓ * U m else 0 := by
            rw [← mul_assoc A.det⁻¹, inv_mul_cancel₀ hA, one_mul]
            by_cases hℓm : ℓ = m <;> simp [hℓm]
  simp_rw [hinner]; simp

private lemma analyticAt_matrix_det {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] [DecidableEq κ] {M : E → Matrix κ κ ℂ} {p₀ : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun p ↦ M p i j) p₀) :
    AnalyticAt ℂ (fun p ↦ (M p).det) p₀ := by
  have heq : (fun p ↦ (M p).det) =
      ∑ σ : Equiv.Perm κ, fun p ↦
        (Equiv.Perm.sign σ : ℤ) • (∏ i ∈ Finset.univ, fun q ↦ M q (σ i) i) p := by
    ext p; simp [Matrix.det_apply', Finset.prod_apply, zsmul_eq_mul]
  rw [heq]
  refine Finset.analyticAt_sum Finset.univ fun σ _ ↦ ?_
  have hprod : AnalyticAt ℂ (∏ i ∈ Finset.univ, fun q ↦ M q (σ i) i) p₀ :=
    Finset.analyticAt_prod Finset.univ fun i _ ↦ hM (σ i) i
  rw [show (fun p ↦ (Equiv.Perm.sign σ : ℤ) • (∏ i ∈ Finset.univ, fun q ↦ M q (σ i) i) p) =
      fun p ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i ∈ Finset.univ, fun q ↦ M q (σ i) i) p by
    ext p; simp [zsmul_eq_mul]]
  exact analyticAt_const.mul hprod

private lemma analyticAt_matrix_adjugate {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype κ] [DecidableEq κ] {M : E → Matrix κ κ ℂ} {p₀ : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun p ↦ M p i j) p₀) (i j : κ) :
    AnalyticAt ℂ (fun p ↦ (M p).adjugate i j) p₀ := by
  simp_rw [Matrix.adjugate_apply]
  refine analyticAt_matrix_det fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne hr]; exact hM r c

private noncomputable def fnModuliOp (n : ℕ) (α : Fin (n * n + 1))
    (H : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  Fin.cases H
    (fun m x ↦ x (finProdFinEquiv.symm m).1 *
      fderiv ℂ H x (Pi.single (finProdFinEquiv.symm m).2 1))
    α

private lemma ofAnalyticAt_fnModuliOp {n : ℕ} (α : Fin (n * n + 1))
    (H : (Fin n → ℂ) → ℂ) (hH : AnalyticAt ℂ H 0) :
    ∃ hGH : AnalyticAt ℂ (fnModuliOp n α H) 0,
      ofAnalyticAt (fnModuliOp n α H) hGH = contactModuliOp n α (ofAnalyticAt H hH) := by
  rcases Fin.eq_zero_or_eq_succ α with rfl | ⟨m, rfl⟩
  · exact ⟨hH, rfl⟩
  · have hfn : fnModuliOp n m.succ H =
        (fun z ↦ z (finProdFinEquiv.symm m).1) *
          fun z ↦ fderiv ℂ H z (Pi.single (finProdFinEquiv.symm m).2 1) := by
      ext z; simp [fnModuliOp]
    rw [hfn]
    refine ⟨(analyticAt_coord_proj (finProdFinEquiv.symm m).1).mul
      (analyticAt_fderiv_single hH (finProdFinEquiv.symm m).2), ?_⟩
    rw [contactModuliOp_succ,
      ← ofAnalyticAt_proj (finProdFinEquiv.symm m).1
        (analyticAt_coord_proj (finProdFinEquiv.symm m).1),
      analyticCoordDeriv_ofAnalyticAt (finProdFinEquiv.symm m).2 H hH,
      ← ofAnalyticAt_mul]

private lemma ofAnalyticAt_sum_mul {n : ℕ} {κ : Type*} [Fintype κ]
    (A B : κ → (Fin n → ℂ) → ℂ)
    (hA : ∀ ℓ, AnalyticAt ℂ (A ℓ) 0) (hB : ∀ ℓ, AnalyticAt ℂ (B ℓ) 0)
    (hsum : AnalyticAt ℂ (fun x ↦ ∑ ℓ : κ, A ℓ x * B ℓ x) 0) :
    ofAnalyticAt (fun x ↦ ∑ ℓ : κ, A ℓ x * B ℓ x) hsum =
      ∑ ℓ : κ, ofAnalyticAt (A ℓ) (hA ℓ) * ofAnalyticAt (B ℓ) (hB ℓ) := by
  apply Subtype.ext
  rw [coe_ofAnalyticAt, AddSubmonoidClass.coe_finsetSum,
    show (fun x ↦ ∑ ℓ : κ, A ℓ x * B ℓ x) = ∑ ℓ : κ, (A ℓ * B ℓ) by ext x; simp,
    ← Germ.coe_coeRingHom (l := 𝓝 (0 : Fin n → ℂ)), map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp [Germ.coe_coeRingHom, coe_ofAnalyticAt]

private lemma exists_analytic_moduli_decomp {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hK : contactModuliIdeal f = contactModuliIdeal g) {s₀ : ℂ}
    (hs₀ : contactModuliIdeal ((1 - s₀) • f + s₀ • g) = contactModuliIdeal f) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (idx : κ → Fin (n * n + 1))
      (f_rep g_rep : (Fin n → ℂ) → ℂ) (hf_an : AnalyticAt ℂ f_rep 0)
      (hg_an : AnalyticAt ℂ g_rep 0)
      (B_rep : κ → (Fin n → ℂ) → ℂ) (C_rep : κ × κ → (Fin n → ℂ) → ℂ),
      ofAnalyticAt f_rep hf_an = f ∧
      ofAnalyticAt g_rep hg_an = g ∧
      (∀ ℓ, AnalyticAt ℂ (B_rep ℓ) 0) ∧
      (∀ p, AnalyticAt ℂ (C_rep p) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Fin n → ℂ),
        (∑ ℓ : κ, B_rep ℓ x *
            fnModuliOp n (idx ℓ) (fun y ↦ (1 - s₀) * f_rep y + s₀ * g_rep y) x =
          g_rep x - f_rep x) ∧
        (∀ k : κ, ∑ ℓ : κ, C_rep (k, ℓ) x *
            fnModuliOp n (idx ℓ) (fun y ↦ (1 - s₀) * f_rep y + s₀ * g_rep y) x =
          fnModuliOp n (idx k) (fun y ↦ g_rep y - f_rep y) x)) := by
  classical
  let K := contactModuliIdeal f
  have mem_K_of_g {x : analyticGerms ℂ (0 : Fin n → ℂ)} (hx : x ∈ contactModuliIdeal g) :
      x ∈ K := by
    change x ∈ contactModuliIdeal f
    rwa [hK]
  let F_germ (s : ℂ) : analyticGerms ℂ (0 : Fin n → ℂ) := (1 - s) • f + s • g
  obtain ⟨κ, _, _, idx, -, b, hb⟩ := exists_fintype_basis_contactModuliOp (K := K) hs₀
  let u (k : κ) : analyticGerms ℂ (0 : Fin n → ℂ) := contactModuliOp n (idx k) (F_germ s₀)
  have hu_mem (k : κ) : u k ∈ K := by
    change contactModuliOp n (idx k) ((1 - s₀) • f + s₀ • g) ∈ contactModuliIdeal f
    rw [← hs₀]
    exact contactModuliOp_mem_contactModuliIdeal (idx k) _
  have hu_span : Ideal.span (Set.range u) = K := by
    refine span_eq_of_le_span_modMaxMulQuot hu_mem ?_
    rintro y hyW
    let W := (K.restrictScalars ℂ).map (modMaxMulQuot K)
    have hmem : (⟨y, hyW⟩ : ↥W) ∈ (⊤ : Submodule ℂ ↥W) := trivial
    rw [← b.span_eq] at hmem
    have hmap := LinearMap.map_span W.subtype (Set.range b)
    rw [← Set.range_comp] at hmap
    have hy_in : y ∈ (Submodule.span ℂ (Set.range b)).map W.subtype := ⟨⟨y, hyW⟩, hmem, rfl⟩
    rw [hmap] at hy_in
    have hrange_eq : Set.range (W.subtype ∘ b) =
        Set.range fun k : κ ↦ modMaxMulQuot K (u k) := by
      congr 1; ext k; exact hb k
    rwa [← hrange_eq]
  have hgf_mem : g - f ∈ Ideal.span (Set.range u) := by
    rw [hu_span]
    exact sub_mem (mem_K_of_g (self_mem_contactModuliIdeal g)) (self_mem_contactModuliIdeal f)
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hgf_mem
  have h_op_gf (k : κ) : contactModuliOp n (idx k) (g - f) ∈ Ideal.span (Set.range u) := by
    rw [hu_span, map_sub]
    exact sub_mem (mem_K_of_g (contactModuliOp_mem_contactModuliIdeal (idx k) g))
      (contactModuliOp_mem_contactModuliIdeal (idx k) f)
  choose c hc using fun k : κ ↦ (Submodule.mem_span_range_iff_exists_fun _).mp (h_op_gf k)
  obtain ⟨f_rep, hf_an, hf_eq⟩ := exists_ofAnalyticAt f
  obtain ⟨g_rep, hg_an, hg_eq⟩ := exists_ofAnalyticAt g
  choose B_rep hB_an hB_eq using fun ℓ : κ ↦ exists_ofAnalyticAt (β ℓ)
  choose C_rep hC_an hC_eq using fun (p : κ × κ) ↦ exists_ofAnalyticAt (c p.1 p.2)
  let F₀_rep (x : Fin n → ℂ) : ℂ := (1 - s₀) * f_rep x + s₀ * g_rep x
  have hF₀_an : AnalyticAt ℂ F₀_rep 0 :=
    (analyticAt_const.mul hf_an).add (analyticAt_const.mul hg_an)
  have hF₀_germ : ofAnalyticAt F₀_rep hF₀_an = F_germ s₀ := by
    dsimp only [F_germ]
    rw [← hf_eq, ← hg_eq, ← ofAnalyticAt_smul, ← ofAnalyticAt_smul, ← ofAnalyticAt_add]
    rfl
  let gf_rep (x : Fin n → ℂ) : ℂ := g_rep x - f_rep x
  have hgf_an : AnalyticAt ℂ gf_rep 0 := hg_an.sub hf_an
  have hgf_germ : ofAnalyticAt gf_rep hgf_an = g - f := by
    rw [← hg_eq, ← hf_eq, ← ofAnalyticAt_sub]
    rfl
  let U_rep (ℓ : κ) : (Fin n → ℂ) → ℂ := fnModuliOp n (idx ℓ) F₀_rep
  have hU_germ (ℓ : κ) : ∃ hU : AnalyticAt ℂ (U_rep ℓ) 0, ofAnalyticAt (U_rep ℓ) hU = u ℓ := by
    obtain ⟨hU, heq⟩ := ofAnalyticAt_fnModuliOp (idx ℓ) F₀_rep hF₀_an
    exact ⟨hU, heq.trans (congrArg (contactModuliOp n (idx ℓ)) hF₀_germ)⟩
  choose hU_an hU_eq using hU_germ
  have hev_gf : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), ∑ ℓ : κ, B_rep ℓ x * U_rep ℓ x = gf_rep x := by
    have hsum_an : AnalyticAt ℂ (fun x ↦ ∑ ℓ : κ, B_rep ℓ x * U_rep ℓ x) 0 := by
      have heq_fn : (fun x ↦ ∑ ℓ : κ, B_rep ℓ x * U_rep ℓ x) =
          ∑ ℓ ∈ Finset.univ, fun x ↦ B_rep ℓ x * U_rep ℓ x := by ext x; simp
      rw [heq_fn]
      exact Finset.analyticAt_sum Finset.univ fun ℓ _ ↦ (hB_an ℓ).mul (hU_an ℓ)
    refine ofAnalyticAt_eq_ofAnalyticAt_iff (hf := hsum_an) (hg := hgf_an) |>.mp ?_
    rw [hgf_germ, ← hβ, ofAnalyticAt_sum_mul B_rep U_rep hB_an hU_an hsum_an]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hB_eq ℓ, hU_eq ℓ, smul_eq_mul]
  have hev_c_each (k : κ) : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ),
      ∑ ℓ : κ, C_rep (k, ℓ) x * U_rep ℓ x = fnModuliOp n (idx k) gf_rep x := by
    obtain ⟨h_op_an, h_op_eq⟩ := ofAnalyticAt_fnModuliOp (idx k) gf_rep hgf_an
    have hsum_an : AnalyticAt ℂ (fun x ↦ ∑ ℓ : κ, C_rep (k, ℓ) x * U_rep ℓ x) 0 := by
      have heq_fn : (fun x ↦ ∑ ℓ : κ, C_rep (k, ℓ) x * U_rep ℓ x) =
          ∑ ℓ ∈ Finset.univ, fun x ↦ C_rep (k, ℓ) x * U_rep ℓ x := by ext x; simp
      rw [heq_fn]
      exact Finset.analyticAt_sum Finset.univ fun ℓ _ ↦ (hC_an (k, ℓ)).mul (hU_an ℓ)
    refine ofAnalyticAt_eq_ofAnalyticAt_iff (hf := hsum_an) (hg := h_op_an) |>.mp ?_
    rw [h_op_eq, hgf_germ, ← hc k,
      ofAnalyticAt_sum_mul (fun ℓ ↦ C_rep (k, ℓ)) U_rep (fun ℓ ↦ hC_an (k, ℓ)) hU_an hsum_an]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hC_eq (k, ℓ), hU_eq ℓ, smul_eq_mul]
  exact ⟨κ, inferInstance, inferInstance, idx, f_rep, g_rep, hf_an, hg_an, B_rep, C_rep,
    hf_eq, hg_eq, hB_an, hC_an, hev_gf.and (Filter.eventually_all.mpr hev_c_each)⟩

private lemma eventually_isContactEquivalent_nhds {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (hK : contactModuliIdeal f = contactModuliIdeal g) {s₀ : ℂ}
    (hs₀ : contactModuliIdeal ((1 - s₀) • f + s₀ • g) = contactModuliIdeal f) :
    ∀ᶠ s in 𝓝 s₀,
      IsContactEquivalent ((1 - s₀) • f + s₀ • g) ((1 - s) • f + s • g) := by
  classical
  obtain ⟨κ, _, _, idx, f_rep, g_rep, hf_an, hg_an, B_rep, C_rep,
    hf_eq, hg_eq, hB_an, hC_an, hev_bc⟩ := exists_analytic_moduli_decomp hK hs₀
  let F_germ (s : ℂ) : analyticGerms ℂ (0 : Fin n → ℂ) := (1 - s) • f + s • g
  let F₀_rep (x : Fin n → ℂ) : ℂ := (1 - s₀) * f_rep x + s₀ * g_rep x
  let gf_rep (x : Fin n → ℂ) : ℂ := g_rep x - f_rep x
  let U_rep (ℓ : κ) : (Fin n → ℂ) → ℂ := fnModuliOp n (idx ℓ) F₀_rep
  let p₀ : (Fin n → ℂ) × ℂ := (0, s₀)
  let F (p : (Fin n → ℂ) × ℂ) : ℂ := (1 - p.2) * f_rep p.1 + p.2 * g_rep p.1
  have hF_an : AnalyticAt ℂ F p₀ :=
    ((analyticAt_const.sub analyticAt_snd).mul (hf_an.comp_of_eq analyticAt_fst rfl)).add
      (analyticAt_snd.mul (hg_an.comp_of_eq analyticAt_fst rfl))
  let M (p : (Fin n → ℂ) × ℂ) : Matrix κ κ ℂ := fun k ℓ ↦
    (if k = ℓ then 1 else 0) + (p.2 - s₀) * C_rep (k, ℓ) p.1
  have hM_an (k ℓ : κ) : AnalyticAt ℂ (fun p ↦ M p k ℓ) p₀ :=
    analyticAt_const.add
      ((analyticAt_snd.sub analyticAt_const).mul ((hC_an (k, ℓ)).comp_of_eq analyticAt_fst rfl))
  have hdet_an : AnalyticAt ℂ (fun p ↦ (M p).det) p₀ := analyticAt_matrix_det hM_an
  have hM0 : M p₀ = 1 := by
    ext k ℓ; simp [M, p₀, Matrix.one_apply]
  have hdet0 : (M p₀).det = 1 := by rw [hM0, Matrix.det_one]
  have hinv_det_an : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ ((M p).det)⁻¹) p₀ :=
    hdet_an.inv (by rw [hdet0]; exact one_ne_zero)
  let w (k : κ) (p : (Fin n → ℂ) × ℂ) : ℂ :=
    ((M p).det)⁻¹ * ∑ ℓ : κ, B_rep ℓ p.1 * (M p).adjugate ℓ k
  have hw_an (k : κ) : AnalyticAt ℂ (w k) p₀ := by
    refine hinv_det_an.mul ?_
    have heq_fn : (fun p : (Fin n → ℂ) × ℂ ↦ ∑ ℓ : κ, B_rep ℓ p.1 * (M p).adjugate ℓ k) =
        ∑ ℓ ∈ Finset.univ, fun p ↦ B_rep ℓ p.1 * (M p).adjugate ℓ k := by ext p; simp
    rw [heq_fn]
    exact Finset.analyticAt_sum Finset.univ fun ℓ _ ↦
      ((hB_an ℓ).comp_of_eq analyticAt_fst rfl).mul (analyticAt_matrix_adjugate hM_an ℓ k)
  let a (p : (Fin n → ℂ) × ℂ) : ℂ := ∑ k : κ, if idx k = 0 then w k p else 0
  have ha_an : AnalyticAt ℂ a p₀ := by
    have heq_fn : a = ∑ k ∈ Finset.univ, fun p ↦ if idx k = 0 then w k p else 0 := by
      ext p; simp [a]
    rw [heq_fn]
    refine Finset.analyticAt_sum Finset.univ fun k _ ↦ ?_
    by_cases hk : idx k = 0
    · simpa [hk] using hw_an k
    · simpa [hk] using analyticAt_const
  let V_term (k : κ) (p : (Fin n → ℂ) × ℂ) : Fin n → ℂ :=
    Fin.cases 0
      (fun m ↦ Pi.single (finProdFinEquiv.symm m).2
        (w k p * p.1 (finProdFinEquiv.symm m).1))
      (idx k)
  let V (p : (Fin n → ℂ) × ℂ) : Fin n → ℂ := ∑ k : κ, V_term k p
  have hV_an : AnalyticAt ℂ V p₀ := by
    have heq_fn : V = ∑ k ∈ Finset.univ, V_term k := by ext p j; simp [V]
    rw [heq_fn]
    refine Finset.analyticAt_sum Finset.univ fun k _ ↦ ?_
    rcases Fin.eq_zero_or_eq_succ (idx k) with hk | ⟨m, hk⟩
    · simp only [V_term, hk, Fin.cases_zero]
      exact analyticAt_const
    · simp only [V_term, hk, Fin.cases_succ]
      let i := (finProdFinEquiv.symm m).1
      let j := (finProdFinEquiv.symm m).2
      have hcoord : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ ↦ p.1 i) p₀ :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt _).comp
          analyticAt_fst
      exact ((ContinuousLinearMap.single ℂ (fun _ : Fin n ↦ ℂ) j).analyticAt _).comp
        ((hw_an k).mul hcoord)
  have hV0 : ∀ᶠ s in 𝓝 s₀, V (0, s) = 0 := Filter.Eventually.of_forall fun s ↦ by
    ext j
    simp only [V, Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases Fin.eq_zero_or_eq_succ (idx k) with hk | ⟨m, hk⟩ <;> simp [V_term, hk]
  have hev_x : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ),
      AnalyticAt ℂ f_rep x ∧ AnalyticAt ℂ g_rep x ∧
      (∑ ℓ : κ, B_rep ℓ x * U_rep ℓ x = gf_rep x) ∧
      (∀ k : κ, ∑ ℓ : κ, C_rep (k, ℓ) x * U_rep ℓ x = fnModuliOp n (idx k) gf_rep x) :=
    hf_an.eventually_analyticAt.and (hg_an.eventually_analyticAt.and hev_bc)
  have hev_det_ne : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 p₀, (M p).det ≠ 0 :=
    hdet_an.continuousAt.eventually_ne (by rw [hdet0]; exact one_ne_zero)
  have hpde : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 p₀,
      fderiv ℂ (fun z : ℂ ↦ F (p.1, z)) p.2 1 =
        a p * F p + fderiv ℂ (fun y : Fin n → ℂ ↦ F (y, p.2)) p.1 (V p) := by
    filter_upwards [continuous_fst.continuousAt.eventually hev_x, hev_det_ne] with p
      ⟨hfx, hgx, hB_x, hC_x⟩ hdet_p
    have hFs_decomp (y : Fin n → ℂ) : F (y, p.2) = F₀_rep y + (p.2 - s₀) * gf_rep y := by
      dsimp only [F, F₀_rep, gf_rep]; ring
    have hdf_s : fderiv ℂ (fun z : ℂ ↦ F (p.1, z)) p.2 1 = gf_rep p.1 := by
      have hlin_z : (fun z : ℂ ↦ F (p.1, z)) =
          fun z : ℂ ↦ f_rep p.1 + z * gf_rep p.1 := by
        ext z; dsimp only [F, gf_rep]; ring
      rw [hlin_z]
      have hd : HasDerivAt (fun z : ℂ ↦ f_rep p.1 + z * gf_rep p.1) (gf_rep p.1) p.2 := by
        simpa using (hasDerivAt_id p.2).mul_const (gf_rep p.1) |>.const_add (f_rep p.1)
      rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have hdf_x : fderiv ℂ (fun y : Fin n → ℂ ↦ F (y, p.2)) p.1 =
        fderiv ℂ F₀_rep p.1 + (p.2 - s₀) • fderiv ℂ gf_rep p.1 := by
      have hF₀_diff : DifferentiableAt ℂ F₀_rep p.1 :=
        ((differentiableAt_const _).mul hfx.differentiableAt).add
          ((differentiableAt_const _).mul hgx.differentiableAt)
      have hgf_diff : DifferentiableAt ℂ gf_rep p.1 :=
        hgx.differentiableAt.sub hfx.differentiableAt
      have heq_y : (fun y : Fin n → ℂ ↦ F (y, p.2)) =
          fun y ↦ F₀_rep y + (p.2 - s₀) • gf_rep y := by
        ext y; simp [hFs_decomp y, smul_eq_mul]
      rw [heq_y]
      exact (hF₀_diff.hasFDerivAt.add (hgf_diff.hasFDerivAt.const_smul (p.2 - s₀))).fderiv
    have hΓ_lin (k : κ) : fnModuliOp n (idx k) (fun y ↦ F (y, p.2)) p.1 =
        ∑ ℓ : κ, M p k ℓ * U_rep ℓ p.1 := by
      have hstep : fnModuliOp n (idx k) (fun y ↦ F (y, p.2)) p.1 =
          U_rep k p.1 + (p.2 - s₀) * fnModuliOp n (idx k) gf_rep p.1 := by
        dsimp only [U_rep]
        rcases Fin.eq_zero_or_eq_succ (idx k) with hk | ⟨m, hk⟩
        · simp [fnModuliOp, hk, hFs_decomp p.1]
        · simp only [fnModuliOp, hk, Fin.cases_succ, hdf_x, add_apply, smul_apply, smul_eq_mul]
          ring
      rw [hstep, ← hC_x k]
      have hkr : U_rep k p.1 = ∑ ℓ : κ, (if k = ℓ then (1 : ℂ) else 0) * U_rep ℓ p.1 := by
        simp
      conv_lhs => rw [hkr]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [M]; ring
    have hrhs_eq : a p * F p + fderiv ℂ (fun y : Fin n → ℂ ↦ F (y, p.2)) p.1 (V p) =
        ∑ k : κ, w k p * fnModuliOp n (idx k) (fun y ↦ F (y, p.2)) p.1 := by
      dsimp only [a, V]
      rw [Finset.sum_mul, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases Fin.eq_zero_or_eq_succ (idx k) with hk | ⟨m, hk⟩
      · simp [V_term, hk, fnModuliOp]
      · simp only [hk, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add, V_term,
          Fin.cases_succ, fnModuliOp]
        let i := (finProdFinEquiv.symm m).1
        let j := (finProdFinEquiv.symm m).2
        have hsingle : (Pi.single j (w k p * p.1 i) : Fin n → ℂ) =
            (w k p * p.1 i) • Pi.single j 1 := by
          ext r; by_cases hr : r = j <;> simp [hr]
        rw [hsingle, map_smul, smul_eq_mul]
        ring
    rw [hdf_s, hrhs_eq]
    simp_rw [hΓ_lin]
    rw [cramer_sum_mul_eq (M p) hdet_p (fun ℓ ↦ B_rep ℓ p.1) (fun m ↦ U_rep m p.1), hB_x]
  filter_upwards [exists_contact_trivialization_nhds hF_an ha_an hV_an hV0 hpde] with s
    ⟨Θ, u_fn, h0src, hΘ0, hΘ_on, hΘsymm, hu_fn_an, hu_fn0, hev_eq⟩
  have hFs_an (z : ℂ) : AnalyticAt ℂ (fun x : Fin n → ℂ ↦ F (x, z)) 0 :=
    show AnalyticAt ℂ (((fun _ ↦ 1 - z) * f_rep) + ((fun _ ↦ z) * g_rep)) 0 from
      (analyticAt_const.mul hf_an).add (analyticAt_const.mul hg_an)
  have hFs_germ (z : ℂ) : ofAnalyticAt (fun x ↦ F (x, z)) (hFs_an z) = F_germ z := by
    dsimp only [F_germ]
    rw [← hf_eq, ← hg_eq, ← ofAnalyticAt_smul, ← ofAnalyticAt_smul, ← ofAnalyticAt_add]
    rfl
  let u_germ := ofAnalyticAt u_fn hu_fn_an
  have hu_unit : IsUnit u_germ := by
    rw [analyticGerms.isUnit_iff, eval_ofAnalyticAt]; exact hu_fn0
  refine IsContactEquivalent.symm ((isContactEquivalent_def (F_germ s) (F_germ s₀)).mpr ?_)
  refine ⟨Θ, h0src, hΘ0, hΘ_on, hΘsymm, hu_unit.unit, ?_⟩
  rw [IsUnit.unit_spec, ← hFs_germ s₀, ← hFs_germ s, pullbackAlgHom_apply,
    pullback_ofAnalyticAt, ← ofAnalyticAt_mul]
  exact ofAnalyticAt_congr (hev_eq.mono fun x hx ↦ hx.symm)

/-- **Equal Contact Moduli Ideals Imply Contact Equivalence** (Mather–Yau / Gaffney–Hauser):
if two holomorphic germs $f, g \in \mathcal{O}_{\mathbb{C}^n, 0}$ have identical contact moduli
ideals $T_{\mathcal{K}}(f) = T_{\mathcal{K}}(g)$, then $f$ and $g$ are contact equivalent. -/
theorem isContactEquivalent_of_contactModuliIdeal_eq {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)}
    (h : contactModuliIdeal f = contactModuliIdeal g) :
    IsContactEquivalent f g := by
  let S : Set ℂ := {s : ℂ | contactModuliIdeal ((1 - s) • f + s • g) ≠ contactModuliIdeal f}
  have hS_fin : S.Finite := finite_contactModuliIdeal_ne h
  let R (s₁ s₂ : ℂ) : Prop :=
    IsContactEquivalent ((1 - s₁) • f + s₁ • g) ((1 - s₂) • f + s₂ • g)
  have hR_eqv : Equivalence R :=
    ⟨fun s ↦ IsContactEquivalent.refl _,
     fun h₁₂ ↦ IsContactEquivalent.symm h₁₂,
     fun h₁₂ h₂₃ ↦ IsContactEquivalent.trans h₁₂ h₂₃⟩
  have hloc : ∀ s₀ ∉ S, ∀ᶠ s in 𝓝 s₀, R s₀ s := fun s₀ hs₀ ↦
    eventually_isContactEquivalent_nhds h (not_not.mp hs₀)
  have h0 : (0 : ℂ) ∉ S := by simp [S]
  have h1 : (1 : ℂ) ∉ S := by simp [S, h.symm]
  simpa [R] using rel_of_locally_rel_on_compl_finite_of_equivalence hS_fin hR_eqv hloc h0 h1

/-- Contact equivalence is characterized by ambient $\mathbb{C}$-algebra automorphisms carrying
$T_{\mathcal{K}}(f)$ onto $T_{\mathcal{K}}(g)$. -/
@[grind =]
theorem isContactEquivalent_iff_exists_algEquiv_map_contactModuliIdeal {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} :
    IsContactEquivalent f g ↔
      ∃ Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ),
        Ideal.map Φ.toRingHom (contactModuliIdeal f) = contactModuliIdeal g := by
  refine ⟨fun hfg ↦ ?_, fun ⟨Φ, hmap⟩ ↦ ?_⟩
  · obtain ⟨Φ, u, hu⟩ := isContactEquivalent_iff_exists_algEquiv_units_mul.mp hfg
    exact ⟨Φ, by rw [map_contactModuliIdeal_algEquiv, ← hu, contactModuliIdeal_units_mul]⟩
  · rw [map_contactModuliIdeal_algEquiv] at hmap
    have hΦ : IsContactEquivalent f (Φ f) :=
      isContactEquivalent_iff_exists_algEquiv_units_mul.mpr ⟨Φ, 1, by simp⟩
    exact hΦ.trans (isContactEquivalent_of_contactModuliIdeal_eq hmap)

end EqualContactModuliHomotopy

/-! ### 3. Mather–Yau and Gaffney–Hauser Contact Classification Theorems -/

section ContactClassification

private noncomputable def quotientAlgEquivOfMapEq {n : ℕ}
    (Φ : analyticGerms ℂ (0 : Fin n → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin n → ℂ))
    {I J : Ideal (analyticGerms ℂ (0 : Fin n → ℂ))}
    (hIJ : Ideal.map Φ.toRingHom I = J) :
    (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ I) ≃ₐ[ℂ]
      (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ J) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ ℂ J).comp Φ.toAlgHom) fun a ha ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← hIJ]
      exact Ideal.mem_map_of_mem Φ.toRingHom ha)
    (Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ ℂ I).comp Φ.symm.toAlgHom) fun b hb ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      have hcomp_id : Φ.symm.toRingHom.comp Φ.toRingHom = RingHom.id _ := by ext x; simp
      have hsymm : Ideal.map Φ.symm.toRingHom J = I := by
        rw [← hIJ, Ideal.map_map, hcomp_id, Ideal.map_id]
      rw [← hsymm]
      exact Ideal.mem_map_of_mem Φ.symm.toRingHom hb)
    (AlgHom.ext fun y ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact congrArg (Ideal.Quotient.mk J) (Φ.apply_symm_apply b))
    (AlgHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (Ideal.Quotient.mk I) (Φ.symm_apply_apply a))

/-- **Gaffney–Hauser Contact Classification Theorem**: two holomorphic function germs
$f, g \in \mathcal{O}_{\mathbb{C}^n, 0}$ (including non-isolated and non-reduced singularities)
are contact equivalent if and only if their contact moduli algebras
$B(f) = \mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} T_{\mathcal{K}}(f)$ and
$B(g) = \mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} T_{\mathcal{K}}(g)$ are isomorphic as
$\mathbb{C}$-algebras. -/
@[grind =]
theorem isContactEquivalent_iff_nonempty_contactModuliAlgebra_algEquiv {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} :
    IsContactEquivalent f g ↔ Nonempty (ContactModuliAlgebra f ≃ₐ[ℂ] ContactModuliAlgebra g) := by
  refine ⟨IsContactEquivalent.nonempty_contactModuliAlgebra_algEquiv, fun ⟨e⟩ ↦ ?_⟩
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
  by_cases hf_m : f ∈ 𝔪
  · have hg_m : g ∈ 𝔪 := by
      by_contra hng
      have : Subsingleton (ContactModuliAlgebra g) :=
        subsingleton_contactModuliAlgebra_iff.mpr hng
      have : Subsingleton (ContactModuliAlgebra f) := e.toEquiv.subsingleton
      exact subsingleton_contactModuliAlgebra_iff.mp inferInstance hf_m
    cases n with
    | zero =>
      dsimp only [𝔪] at hf_m hg_m
      rw [maximalIdeal_zero_eq_bot] at hf_m hg_m
      rw [(Submodule.mem_bot _).mp hf_m, (Submodule.mem_bot _).mp hg_m]
    | succ m =>
      have hn : 0 < m + 1 := Nat.succ_pos m
      have hbij_iff : Function.Bijective (algebraMap ℂ (ContactModuliAlgebra f)) ↔
          Function.Bijective (algebraMap ℂ (ContactModuliAlgebra g)) := by
        have hcomp : ⇑e ∘ algebraMap ℂ (ContactModuliAlgebra f) =
            algebraMap ℂ (ContactModuliAlgebra g) := funext e.commutes
        rw [← hcomp]
        exact ⟨fun h ↦ e.bijective.comp h, fun ⟨hi, hs⟩ ↦
          ⟨fun a b hab ↦ hi (congrArg e hab), fun x ↦ by
            obtain ⟨c, hc⟩ := hs (e x); exact ⟨c, e.injective hc⟩⟩⟩
      by_cases hf_sq : f ∈ 𝔪 ^ 2
      · have hg_sq : g ∈ 𝔪 ^ 2 := by
          by_contra hgsq
          have hbg := (bijective_algebraMap_contactModuliAlgebra_iff hn).mpr ⟨hg_m, hgsq⟩
          exact ((bijective_algebraMap_contactModuliAlgebra_iff hn).mp (hbij_iff.mpr hbg)).2 hf_sq
        let eQ : (analyticGerms ℂ (0 : Fin (m + 1) → ℂ) ⧸ contactModuliIdeal f) ≃ₐ[ℂ]
            (analyticGerms ℂ (0 : Fin (m + 1) → ℂ) ⧸ contactModuliIdeal g) :=
          (contactModuliQuotientAlgEquiv f).trans
            (e.trans (contactModuliQuotientAlgEquiv g).symm)
        obtain ⟨Φ, -, hmap⟩ := exists_algEquiv_of_quotient_algEquiv
          (contactModuliIdeal_le_maximalIdeal_sq_of_mem_sq hf_sq)
          (contactModuliIdeal_le_maximalIdeal_sq_of_mem_sq hg_sq) eQ
        exact isContactEquivalent_iff_exists_algEquiv_map_contactModuliIdeal.mpr ⟨Φ, hmap⟩
      · have hg_nsq : g ∉ 𝔪 ^ 2 := by
          have hbf := (bijective_algebraMap_contactModuliAlgebra_iff hn).mpr ⟨hf_m, hf_sq⟩
          exact ((bijective_algebraMap_contactModuliAlgebra_iff hn).mp (hbij_iff.mp hbf)).2
        exact isContactEquivalent_of_mem_notMem_sq hf_m hf_sq hg_m hg_nsq
  · have hg_nm : g ∉ 𝔪 := by
      have : Subsingleton (ContactModuliAlgebra f) :=
        subsingleton_contactModuliAlgebra_iff.mpr hf_m
      have : Subsingleton (ContactModuliAlgebra g) := e.symm.toEquiv.subsingleton
      exact subsingleton_contactModuliAlgebra_iff.mp inferInstance
    exact IsContactEquivalent.of_notMem_maximalIdeal hf_m hg_nm

/-- **Local Analytic Algebra Contact Classification**: two holomorphic function germs
$f, g \in \mathcal{O}_{\mathbb{C}^n, 0}$ are contact equivalent if and only if their hypersurface
local analytic algebras $\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} (f)$ and
$\mathcal{O}_{\mathbb{C}^n, 0} \mathbin{/} (g)$ are isomorphic as $\mathbb{C}$-algebras. -/
@[grind =]
theorem isContactEquivalent_iff_nonempty_quotient_span_algEquiv {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} :
    IsContactEquivalent f g ↔
      Nonempty ((analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {f}) ≃ₐ[ℂ]
        (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {g})) := by
  refine ⟨fun hfg ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨Φ, hspan⟩ := isContactEquivalent_iff_exists_algEquiv_map_span.mp hfg
    exact ⟨quotientAlgEquivOfMapEq Φ hspan⟩
  · let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin n → ℂ))
    by_cases hf_m : f ∈ 𝔪
    · have hg_m : g ∈ 𝔪 := by
        by_contra hng
        have : Subsingleton (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {g}) :=
          subsingleton_quotient_span_iff.mpr hng
        have : Subsingleton (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {f}) :=
          e.toEquiv.subsingleton
        exact subsingleton_quotient_span_iff.mp inferInstance hf_m
      by_cases hf_sq : f ∈ 𝔪 ^ 2
      · have hg_sq : g ∈ 𝔪 ^ 2 :=
          (mem_maximalIdeal_sq_iff_of_quotient_span_algEquiv e).mp hf_sq
        obtain ⟨Φ, -, hspan⟩ := exists_algEquiv_of_quotient_algEquiv
          ((Ideal.span_singleton_le_iff_mem _).mpr hf_sq)
          ((Ideal.span_singleton_le_iff_mem _).mpr hg_sq) e
        exact isContactEquivalent_iff_exists_algEquiv_map_span.mpr ⟨Φ, hspan⟩
      · have hg_nsq : g ∉ 𝔪 ^ 2 := fun hgsq ↦
          hf_sq ((mem_maximalIdeal_sq_iff_of_quotient_span_algEquiv e).mpr hgsq)
        exact isContactEquivalent_of_mem_notMem_sq hf_m hf_sq hg_m hg_nsq
    · have hg_nm : g ∉ 𝔪 := by
        have : Subsingleton (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {f}) :=
          subsingleton_quotient_span_iff.mpr hf_m
        have : Subsingleton (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {g}) :=
          e.symm.toEquiv.subsingleton
        exact subsingleton_quotient_span_iff.mp inferInstance
      exact IsContactEquivalent.of_notMem_maximalIdeal hf_m hg_nm

/-- Isomorphism of contact moduli algebras is equivalent to isomorphism of hypersurface local
analytic algebras for all holomorphic germs $f, g \in \mathcal{O}_{\mathbb{C}^n, 0}$. -/
theorem nonempty_contactModuliAlgebra_algEquiv_iff_nonempty_quotient_span_algEquiv {n : ℕ}
    {f g : analyticGerms ℂ (0 : Fin n → ℂ)} :
    Nonempty (ContactModuliAlgebra f ≃ₐ[ℂ] ContactModuliAlgebra g) ↔
      Nonempty ((analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {f}) ≃ₐ[ℂ]
        (analyticGerms ℂ (0 : Fin n → ℂ) ⧸ Ideal.span {g})) := by
  rw [← isContactEquivalent_iff_nonempty_contactModuliAlgebra_algEquiv,
    isContactEquivalent_iff_nonempty_quotient_span_algEquiv]

end ContactClassification

/-! ### 4. Non-Isolated Gaffney–Hauser Witness on $\mathbb{C}^2$ -/

section NonIsolatedWitness

/-- On $\mathbb{C}^2$, the non-isolated double-line germ $z_0^2 \in \mathcal{O}_{\mathbb{C}^2, 0}$
has infinite Tjurina number $\tau(z_0^2) = \infty$. -/
theorem tjurinaNumber_holomorphicCoord_sq_dim_two :
    RingTheory.tjurinaNumber (analyticCoordDeriv 2) (holomorphicCoord 2 0 ^ 2) = ⊤ := by
  let z₀ := holomorphicCoord 2 0
  let z₁ := holomorphicCoord 2 1
  let f := z₀ ^ 2
  let ι₁ : (Fin 1 → ℂ) → (Fin 2 → ℂ) := fun t k ↦ if k = 0 then 0 else t 0
  have hι₁_eq : ι₁ = ∑ k : Fin 2, fun t : Fin 1 → ℂ ↦
      Pi.single k (if k = 0 then 0 else t 0) := by ext t k; simp [ι₁]
  have hι₁_an : AnalyticAt ℂ ι₁ 0 := by
    rw [hι₁_eq]
    refine Finset.analyticAt_sum Finset.univ fun k _ ↦
      ((ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ ℂ) k).analyticAt _).comp ?_
    by_cases hk : k = 0
    · simpa [hk] using analyticAt_const
    · simpa [hk] using analyticAt_coord_proj (0 : Fin 1)
  have hι₁0 : ι₁ 0 = 0 := by ext k; simp [ι₁]
  let ev₁ := pullbackAlgHom ι₁ hι₁_an hι₁0
  have hev_z₀ : ev₁ z₀ = 0 := by
    dsimp only [z₀]
    rw [pullbackAlgHom_apply, ← ofAnalyticAt_proj 0 (analyticAt_coord_proj 0),
      pullback_ofAnalyticAt, ← ofAnalyticAt_zero]
    exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp [ι₁])
  have hev_z₁ : ev₁ z₁ = holomorphicCoord 1 0 := by
    dsimp only [z₁]
    rw [pullbackAlgHom_apply, ← ofAnalyticAt_proj 1 (analyticAt_coord_proj 1),
      pullback_ofAnalyticAt, ← ofAnalyticAt_proj 0 (analyticAt_coord_proj 0)]
    exact ofAnalyticAt_congr (.of_forall fun t ↦ by simp [ι₁])
  have hker_tjurina : RingTheory.tjurinaIdeal (analyticCoordDeriv 2) f ≤
      RingHom.ker ev₁.toRingHom := by
    rw [RingTheory.tjurinaIdeal_le_iff]
    refine ⟨?_, fun j ↦ ?_⟩
    · change ev₁ (z₀ ^ 2) = 0; rw [map_pow, hev_z₀, sq, zero_mul]
    · change ev₁ (analyticCoordDeriv 2 j (z₀ ^ 2)) = 0
      rw [sq, (analyticCoordDeriv 2 j).leibniz, smul_eq_mul,
        map_add, map_mul, hev_z₀, zero_mul, add_zero]
  let v (m : ℕ) : RingTheory.TjurinaAlgebra (analyticCoordDeriv 2) f :=
    RingTheory.mkTjurina (analyticCoordDeriv 2) f (z₁ ^ m)
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s c hsum m₀ hm₀
    have hmk : RingTheory.mkTjurina (analyticCoordDeriv 2) f
        (∑ m ∈ s, c m • z₁ ^ m) = 0 := by simpa [map_sum, map_smul, v] using hsum
    have hev0 : ev₁ (∑ m ∈ s, c m • z₁ ^ m) = 0 :=
      hker_tjurina (RingTheory.mkTjurina_eq_zero_iff.mp hmk)
    rw [map_sum] at hev0; simp_rw [map_smul] at hev0
    have hpoly_eq : ∑ m ∈ s, c m • ev₁ (z₁ ^ m) =
        mvPolynomialToGerm 1 (∑ m ∈ s, MvPolynomial.C (c m) * MvPolynomial.X 0 ^ m) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_pow, hev_z₁, map_mul, map_pow, mvPolynomialToGerm_X, Algebra.smul_def,
        ← MvPolynomial.algebraMap_eq, (mvPolynomialToGerm 1).commutes]
    rw [hpoly_eq] at hev0
    have hP0 : (∑ m ∈ s, MvPolynomial.C (c m) * (MvPolynomial.X (0 : Fin 1) :
        MvPolynomial (Fin 1) ℂ) ^ m) = 0 :=
      (map_eq_zero_iff _ (mvPolynomialToGerm_injective 1)).mp hev0
    have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single (0 : Fin 1) m₀)) hP0
    simp only [map_sum, map_zero, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hcoeff
    simpa [hm₀] using hcoeff
  have hnot_fin : ¬ Module.Finite ℂ (RingTheory.TjurinaAlgebra (analyticCoordDeriv 2) f) := by
    intro hfin
    let N := Module.finrank ℂ (RingTheory.TjurinaAlgebra (analyticCoordDeriv 2) f)
    have hle := (hli.comp (Fin.val : Fin (N + 1) → ℕ) Fin.val_injective).fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle; omega
  rw [RingTheory.tjurinaNumber_def]
  by_contra hne; change Module.length ℂ _ ≠ ⊤ at hne
  rw [Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian] at hne
  have := hne.1; exact hnot_fin inferInstance

/-- On $\mathbb{C}^2$, the contact moduli algebra $B(z_0^2)$ has infinite $\mathbb{C}$-module
length. -/
theorem length_contactModuliAlgebra_holomorphicCoord_sq_dim_two :
    Module.length ℂ (ContactModuliAlgebra (holomorphicCoord 2 0 ^ 2)) = ⊤ := by
  let f := holomorphicCoord 2 0 ^ 2
  have hle_ideal : contactModuliIdeal f ≤ RingTheory.tjurinaIdeal (analyticCoordDeriv 2) f := by
    rw [contactModuliIdeal_le_iff]
    exact ⟨RingTheory.self_mem_tjurinaIdeal _ f, fun i j ↦
      Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_tjurinaIdeal _ f j)⟩
  let π : ContactModuliAlgebra f →ₐ[ℂ] RingTheory.TjurinaAlgebra (analyticCoordDeriv 2) f :=
    (Ideal.Quotient.liftₐ (contactModuliIdeal f)
      (RingTheory.mkTjurina (analyticCoordDeriv 2) f)
      fun _ ha ↦ RingTheory.mkTjurina_eq_zero_iff.mpr (hle_ideal ha)).comp
      (contactModuliQuotientAlgEquiv f).symm.toAlgHom
  have hπ_surj : Function.Surjective π.toLinearMap := fun y ↦ by
    obtain ⟨a, rfl⟩ := RingTheory.mkTjurina_surjective (analyticCoordDeriv 2) f y
    refine ⟨mkContactModuli f a, ?_⟩
    have hsymm : (contactModuliQuotientAlgEquiv f).symm (mkContactModuli f a) =
        Ideal.Quotient.mk (contactModuliIdeal f) a :=
      (contactModuliQuotientAlgEquiv f).symm_apply_eq.mpr rfl
    simp only [π, AlgHom.coe_toLinearMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsymm]
    rfl
  have hlen_le := Module.length_le_of_surjective π.toLinearMap hπ_surj
  rw [← RingTheory.tjurinaNumber_def, tjurinaNumber_holomorphicCoord_sq_dim_two] at hlen_le
  exact top_unique hlen_le

/-- **Non-Isolated Gaffney–Hauser Witness**: on $\mathbb{C}^2$, the distinct non-isolated
non-reduced germs $f = z_0^2$ and $g = (z_0 + z_1)^2$ have infinite Tjurina numbers
$\tau(f) = \tau(g) = \infty$, infinite-length contact moduli algebras, isomorphic contact moduli
algebras $B(f) \simeq_{\mathbb{C}} B(g)$, and hence $f \sim_{\mathcal{K}} g$ by the
Gaffney–Hauser Contact Classification Theorem. -/
theorem nonisolated_gaffney_hauser_witness :
    let z₀ := holomorphicCoord 2 0
    let z₁ := holomorphicCoord 2 1
    let f := z₀ ^ 2
    let g := (z₀ + z₁) ^ 2
    f ≠ g ∧
      RingTheory.tjurinaNumber (analyticCoordDeriv 2) f = ⊤ ∧
      RingTheory.tjurinaNumber (analyticCoordDeriv 2) g = ⊤ ∧
      Module.length ℂ (ContactModuliAlgebra f) = ⊤ ∧
      Nonempty (ContactModuliAlgebra f ≃ₐ[ℂ] ContactModuliAlgebra g) ∧
      IsContactEquivalent f g ∧
      analyticTjurinaNumber f = analyticTjurinaNumber g := by
  intro z₀ z₁ f g
  have hf_ne_g : f ≠ g := fun hfg ↦ by
    have hd_f : eval 0 (analyticCoordDeriv 2 1 (analyticCoordDeriv 2 1 f)) = 0 := by
      have h1 : analyticCoordDeriv 2 1 f = 0 := by
        dsimp only [f]
        rw [sq, (analyticCoordDeriv 2 1).leibniz, analyticCoordDeriv_holomorphicCoord]; simp
      rw [h1, map_zero, map_zero]
    have hd_g : eval 0 (analyticCoordDeriv 2 1 (analyticCoordDeriv 2 1 g)) = 2 := by
      have hsub : analyticCoordDeriv 2 1 (z₀ + z₁) = 1 := by
        rw [map_add, analyticCoordDeriv_holomorphicCoord, analyticCoordDeriv_holomorphicCoord]
        simp
      have h1 : analyticCoordDeriv 2 1 g = (z₀ + z₁) + (z₀ + z₁) := by
        dsimp only [g]; rw [sq, (analyticCoordDeriv 2 1).leibniz, hsub]; simp
      rw [h1, map_add, hsub, map_add, map_one]; norm_num
    have heq : eval 0 (analyticCoordDeriv 2 1 (analyticCoordDeriv 2 1 f)) =
        eval 0 (analyticCoordDeriv 2 1 (analyticCoordDeriv 2 1 g)) := by rw [hfg]
    exact (by norm_num : (0 : ℂ) ≠ 2) (hd_f.symm.trans (heq.trans hd_g))
  let 𝔪 := IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : Fin 2 → ℂ))
  have hy₁ : ∀ i : Fin 2, (![z₀ + z₁, z₁] : Fin 2 → _) i ∈ 𝔪 := fun i ↦ by
    fin_cases i
    · exact add_mem (holomorphicCoord_mem_maximalIdeal 2 0)
        (holomorphicCoord_mem_maximalIdeal 2 1)
    · exact holomorphicCoord_mem_maximalIdeal 2 1
  have hy₂ : ∀ i : Fin 2, (![z₀ - z₁, z₁] : Fin 2 → _) i ∈ 𝔪 := fun i ↦ by
    fin_cases i
    · exact sub_mem (holomorphicCoord_mem_maximalIdeal 2 0)
        (holomorphicCoord_mem_maximalIdeal 2 1)
    · exact holomorphicCoord_mem_maximalIdeal 2 1
  let Ψ₁ := liftHolomorphicCoord ![z₀ + z₁, z₁] hy₁
  let Ψ₂ := liftHolomorphicCoord ![z₀ - z₁, z₁] hy₂
  have hcomp₁₂ : Ψ₁.comp Ψ₂ = AlgHom.id ℂ _ := by
    refine algHom_ext_holomorphicCoord fun i ↦ ?_
    fin_cases i <;> simp [Ψ₁, Ψ₂, z₀, z₁]
  have hcomp₂₁ : Ψ₂.comp Ψ₁ = AlgHom.id ℂ _ := by
    refine algHom_ext_holomorphicCoord fun i ↦ ?_
    fin_cases i <;> simp [Ψ₁, Ψ₂, z₀, z₁]
  let Φ : analyticGerms ℂ (0 : Fin 2 → ℂ) ≃ₐ[ℂ] analyticGerms ℂ (0 : Fin 2 → ℂ) :=
    AlgEquiv.ofAlgHom Ψ₁ Ψ₂ hcomp₁₂ hcomp₂₁
  have hΦf : Φ f = g := by
    change Ψ₁ (z₀ ^ 2) = (z₀ + z₁) ^ 2
    rw [map_pow, liftHolomorphicCoord_holomorphicCoord]
    rfl
  have hmap_K : Ideal.map Φ.toRingHom (contactModuliIdeal f) = contactModuliIdeal g := by
    rw [map_contactModuliIdeal_algEquiv, hΦf]
  have hnonempty : Nonempty (ContactModuliAlgebra f ≃ₐ[ℂ] ContactModuliAlgebra g) :=
    ⟨contactModuliAlgebraEquivOfMapEq Φ hmap_K⟩
  have hcontact : IsContactEquivalent f g :=
    isContactEquivalent_iff_nonempty_contactModuliAlgebra_algEquiv.mpr hnonempty
  have hτf : RingTheory.tjurinaNumber (analyticCoordDeriv 2) f = ⊤ :=
    tjurinaNumber_holomorphicCoord_sq_dim_two
  have hτg : RingTheory.tjurinaNumber (analyticCoordDeriv 2) g = ⊤ := by
    have hmap_T : Ideal.map Φ.toRingHom (RingTheory.tjurinaIdeal (analyticCoordDeriv 2) f) =
        RingTheory.tjurinaIdeal (analyticCoordDeriv 2) g := by
      have hsup_eq (h : analyticGerms ℂ (0 : Fin 2 → ℂ)) :
          RingTheory.tjurinaIdeal (analyticCoordDeriv 2) h = analyticTjurinaIdeal h := by
        rw [RingTheory.tjurinaIdeal_def, analyticTjurinaIdeal_eq_sup, analyticJacobianIdeal_def]
      rw [hsup_eq f, hsup_eq g, map_analyticTjurinaIdeal_algEquiv, hΦf]
    let qF := (Ideal.quotientEquivAlgOfEq ℂ
        (RingTheory.ker_mkTjurina (analyticCoordDeriv 2) f).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective
        (RingTheory.mkTjurina_surjective (analyticCoordDeriv 2) f))
    let qG := (Ideal.quotientEquivAlgOfEq ℂ
        (RingTheory.ker_mkTjurina (analyticCoordDeriv 2) g).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective
        (RingTheory.mkTjurina_surjective (analyticCoordDeriv 2) g))
    let eT := qF.symm.trans ((quotientAlgEquivOfMapEq Φ hmap_T).trans qG)
    rw [RingTheory.tjurinaNumber_def, ← eT.toLinearEquiv.length_eq,
      ← RingTheory.tjurinaNumber_def, hτf]
  exact ⟨hf_ne_g, hτf, hτg, length_contactModuliAlgebra_holomorphicCoord_sq_dim_two,
    hnonempty, hcontact, hcontact.analyticTjurinaNumber_eq⟩

end NonIsolatedWitness

end SingularityTheory
