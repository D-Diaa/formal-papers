module

public import PaperLib.AlgebraicGeometry.BlasiusRogawskiEichlerShimura.HeckeSatakeCharpoly
public import PaperLib.RepresentationTheory.Langlands.SatakeParameter
public import TauCeti.RingTheory.Polynomial.PrescribedPowerSums
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.LinearAlgebra.Charpoly.Quotient
public import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Eichler–Shimura Congruence Relations, Kottwitz Equivalence, and Wedderburn Constituent Rigidity

This module establishes the spectral, exact-sequence, trace-polynomial, and Wedderburn-constituent
theorems for linear operators satisfying Eichler–Shimura congruence polynomial relations:

1. **Spectral annihilation & exact sequences**: Satake specialization factoring
   (`map_evalSatake_eichlerShimuraPoly`), eigenvalue containment (`hasEigenvalue_mem`),
   characteristic-polynomial divisibility (`charpoly_dvd`), characteristic root containment
   (`roots_subset`), conjugation invariance (`aeval_conj_equiv`), short exact sequence
   multiplicativity and annihilation descent (`charpoly_shortExact`, `aeval_shortExact`),
   splitting (`splits_charpoly`), root-multiset factorization (`charpoly_eq_pow_of_roots`),
   irreducible power factorization (`exists_charpoly_eq_pow_of_irreducible`), and spectral mapping
   for characteristic polynomials and traces (`charpoly_aeval`, `trace_aeval`).
2. **Full 4-way Kottwitz equivalence, Satake representation & Wedderburn constituent rigidity**:
   the general 4-way Kottwitz equivalence (`kottwitz_eichlerShimura_tfae`), the distinct-root
   eigenspace refinement (`kottwitz_eichlerShimura_distinct_tfae`, and multiplicity-one form
   `kottwitz_eichlerShimura_multiplicityOne_tfae`), the unramified Satake representation
   characteristic polynomial (`charpoly_unramifiedSatakeRep`), and Wedderburn central-idempotent
   block factorization (`wedderburn_charpoly_block_prod`).

All declarations are proved unconditionally from standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Finset Polynomial

namespace AlgebraicGeometry.EichlerShimura

section SpectralAndExactSequences

/-- Mapping `eichlerShimuraPoly n (sqrtQ ^ 2) T` along `φ : A →+* R` under the Satake evaluation
hypothesis yields `∏ i : Fin n, (X - C (φ (sqrtQ ^ (n - 1) * x i)))`. -/
theorem map_evalSatake_eichlerShimuraPoly {A R : Type*} [CommRing A] [CommRing R]
    (φ : A →+* R) (n : ℕ) (sqrtQ : A) (x : Fin n → A) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j) :
    (eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (φ (sqrtQ ^ (n - 1) * x i))) := by
  rw [evalSatake_eichlerShimuraPoly n sqrtQ x T hT, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private lemma charpoly_dvd_pow_of_aeval_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {f : Module.End K V} {p : K[X]}
    (hf : Polynomial.aeval f p = 0) :
    f.charpoly ∣ p ^ Module.finrank K V := by
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  have hinj : Function.Injective ι := ι.injective
  have hL : (f.baseChange L).charpoly ∣ (p.map ι) ^ Module.finrank K V := by
    let g : Module.End L (TensorProduct K L V) := f.baseChange L
    have hsplit : g.charpoly.Splits := IsAlgClosed.splits g.charpoly
    have hprod : g.charpoly = (g.charpoly.roots.map fun μ ↦ X - C μ).prod :=
      hsplit.eq_prod_roots_of_monic g.charpoly_monic
    have haeval : Polynomial.aeval g (p.map ι) = 0 := by
      have h1 : (Polynomial.aeval f p).baseChange L = 0 := by rw [hf]; simp
      have h2 : (Polynomial.aeval f p).baseChange L = Polynomial.aeval g (p.map ι) := by
        have hmap : (Polynomial.aeval f p).baseChange L = Polynomial.aeval g p :=
          (Polynomial.aeval_algHom_apply (Module.End.baseChangeHom K L V) f p).symm
        rw [hmap, Polynomial.aeval_eq_aeval_map
          (IsScalarTower.algebraMap_eq K L (Module.End L (TensorProduct K L V))).symm p g]
      exact h2.symm.trans h1
    have hdvd_each : ∀ μ ∈ g.charpoly.roots, X - C μ ∣ p.map ι := by
      intro μ hμ
      rw [Polynomial.dvd_iff_isRoot]
      have heig : g.HasEigenvalue μ :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly g μ).mpr (Polynomial.isRoot_of_mem_roots hμ)
      rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heig
      obtain ⟨v, hv_mem, hv_ne⟩ := heig
      have h0 : (Polynomial.aeval g (p.map ι)) v = 0 := by rw [haeval, LinearMap.zero_apply]
      rw [Module.End.aeval_apply_of_hasEigenvector ⟨hv_mem, hv_ne⟩] at h0
      exact (smul_eq_zero.mp h0).resolve_right hv_ne
    have hdvd_card : g.charpoly ∣ (p.map ι) ^ g.charpoly.roots.card := by
      have hsub : ∀ μ ∈ g.charpoly.roots, X - C μ ∣ p.map ι := hdvd_each
      conv_lhs => rw [hprod]
      clear hprod
      generalize g.charpoly.roots = s at hsub ⊢
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons μ s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_dvd_mul (hsub μ (Multiset.mem_cons_self μ s))
          (ih fun ν hν ↦ hsub ν (Multiset.mem_cons_of_mem hν))
    have hcard_le : g.charpoly.roots.card ≤ Module.finrank K V := by
      calc g.charpoly.roots.card
          ≤ g.charpoly.natDegree := Polynomial.card_roots' g.charpoly
        _ = Module.finrank L (TensorProduct K L V) := LinearMap.charpoly_natDegree g
        _ = Module.finrank K V := Module.finrank_baseChange
    exact hdvd_card.trans (pow_dvd_pow (p.map ι) hcard_le)
  rw [LinearMap.charpoly_baseChange, ← Polynomial.map_pow] at hL
  exact (Polynomial.map_dvd_map ι hinj f.charpoly_monic).mp hL

/-- Eigenvalues of an endomorphism `f` annihilated by `(eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ`
under the Satake evaluation hypothesis lie in `{φ (sqrtQ ^ (n - 1) * x i) | i : Fin n}`. -/
theorem hasEigenvalue_mem {A K V : Type*} [CommRing A] [Field K] [AddCommGroup V]
    [Module K V] (φ : A →+* K) (n : ℕ) (sqrtQ : A) (x : Fin n → A) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j)
    {f : Module.End K V}
    (hf : Polynomial.aeval f ((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ) = 0)
    {μ : K} (hμ : f.HasEigenvalue μ) :
    μ ∈ Set.range (fun i : Fin n ↦ φ (sqrtQ ^ (n - 1) * x i)) := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hμ
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ
  have h0 : Polynomial.aeval f ((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ) v = 0 := by
    rw [hf, LinearMap.zero_apply]
  rw [Module.End.aeval_apply_of_hasEigenvector ⟨hv_mem, hv_ne⟩] at h0
  have hev : ((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ).eval μ = 0 :=
    (smul_eq_zero.mp h0).resolve_right hv_ne
  rw [map_evalSatake_eichlerShimuraPoly φ n sqrtQ x T hT, Polynomial.eval_prod] at hev
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, hi.symm⟩

/-- Characteristic-polynomial divisibility: if `(eichlerShimuraPoly n q T).map φ` annihilates
`f : Module.End K V`, then `f.charpoly` divides `((eichlerShimuraPoly n q T).map φ) ^ finrank K V`.
-/
theorem charpoly_dvd {A K V : Type*} [Ring A] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : A →+* K) (n : ℕ) (q : A) (T : ℕ → A)
    {f : Module.End K V} (hf : Polynomial.aeval f ((eichlerShimuraPoly n q T).map φ) = 0) :
    f.charpoly ∣ ((eichlerShimuraPoly n q T).map φ) ^ Module.finrank K V :=
  charpoly_dvd_pow_of_aeval_eq_zero hf

/-- Characteristic roots of an endomorphism annihilated by
`(eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ` under the Satake evaluation hypothesis are contained
in `{φ (sqrtQ ^ (n - 1) * x i) | i : Fin n}`. -/
theorem roots_subset {A K V : Type*} [CommRing A] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : A →+* K) (n : ℕ) (sqrtQ : A) (x : Fin n → A) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j)
    {f : Module.End K V}
    (hf : Polynomial.aeval f ((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ) = 0) :
    {μ : K | μ ∈ f.charpoly.roots} ⊆ Set.range (fun i : Fin n ↦ φ (sqrtQ ^ (n - 1) * x i)) := by
  intro μ hμ
  exact hasEigenvalue_mem φ n sqrtQ x T hT hf
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mpr (Polynomial.isRoot_of_mem_roots hμ))

/-- Conjugation by a linear equivalence `e : M ≃ₗ[R] N` preserves Eichler–Shimura polynomial
annihilation. -/
theorem aeval_conj_equiv {A R M N : Type*} [Ring A] [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (φ : A →+* R) (n : ℕ) (q : A) (T : ℕ → A)
    (e : M ≃ₗ[R] N) {f : Module.End R M}
    (hf : Polynomial.aeval f ((eichlerShimuraPoly n q T).map φ) = 0) :
    Polynomial.aeval (e.conj f) ((eichlerShimuraPoly n q T).map φ) = 0 := by
  have hcomm : (e.conj f) ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ f := by
    ext m
    simp
  have ha := Module.End.aeval_comp_of_comp_eq hcomm ((eichlerShimuraPoly n q T).map φ)
  rw [hf, LinearMap.comp_zero] at ha
  ext y
  have hy := LinearMap.congr_fun ha (e.symm y)
  simpa using hy

/-- For any short exact sequence `0 → N --j--> M --π--> Q → 0` of finite free `R`-modules with
compatible endomorphisms `fN`, `fM`, `fQ`, the characteristic polynomial satisfies
`fM.charpoly = fN.charpoly * fQ.charpoly`. -/
theorem charpoly_shortExact {R N M Q : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [AddCommGroup Q] [Module R Q]
    [Module.Free R Q] [Module.Finite R Q] (j : N →ₗ[R] M) (π : M →ₗ[R] Q)
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hex : LinearMap.range j = LinearMap.ker π)
    (fN : Module.End R N) (fM : Module.End R M) (fQ : Module.End R Q)
    (hj_comm : j ∘ₗ fN = fM ∘ₗ j) (hπ_comm : π ∘ₗ fM = fQ ∘ₗ π) :
    fM.charpoly = fN.charpoly * fQ.charpoly := by
  let W : Submodule R M := LinearMap.range j
  have hW : W ≤ W.comap fM := by
    rintro _ ⟨v, rfl⟩
    exact ⟨fN v, LinearMap.congr_fun hj_comm v⟩
  let eN : N ≃ₗ[R] W := LinearEquiv.ofInjective j hj
  let eQ : (M ⧸ W) ≃ₗ[R] Q :=
    (Submodule.quotEquivOfEq W (LinearMap.ker π) hex).trans (π.quotKerEquivOfSurjective hπ)
  have _ : Module.Free R W := Module.Free.of_equiv eN
  have _ : Module.Finite R W := Module.Finite.equiv eN
  have _ : Module.Free R (M ⧸ W) := Module.Free.of_equiv eQ.symm
  have _ : Module.Finite R (M ⧸ W) := Module.Finite.equiv eQ.symm
  have heN : eN.conj fN = fM.restrict hW := by
    ext x
    obtain ⟨v, hv⟩ := x.2
    have hx : x = eN v := Subtype.ext hv.symm
    rw [hx]
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, eN,
      LinearMap.restrict_apply]
    exact LinearMap.congr_fun hj_comm v
  have heQ : eQ.conj (W.mapQ W fM hW) = fQ := by
    ext q
    obtain ⟨m, rfl⟩ := hπ q
    have hm : eQ (W.mkQ m) = π m := rfl
    have hpre : eQ.symm (π m) = W.mkQ m := by
      rw [← hm, LinearEquiv.symm_apply_apply]
    simp only [LinearEquiv.conj_apply_apply, hpre]
    exact LinearMap.congr_fun hπ_comm m
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W fM hW, ← heN,
    eN.charpoly_conj, ← eQ.charpoly_conj (W.mapQ W fM hW), heQ]

/-- In a short exact sequence `0 → N --j--> M --π--> Q → 0` of finite free `R`-modules with
compatible endomorphisms `fN`, `fM`, `fQ`, `fM.charpoly = fN.charpoly * fQ.charpoly` and
Eichler–Shimura annihilation descends from `M` to `N` and `Q`. -/
theorem aeval_shortExact {A R N M Q : Type*} [Ring A] [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [AddCommGroup Q] [Module R Q]
    [Module.Free R Q] [Module.Finite R Q] (j : N →ₗ[R] M) (π : M →ₗ[R] Q)
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hex : LinearMap.range j = LinearMap.ker π)
    (fN : Module.End R N) (fM : Module.End R M) (fQ : Module.End R Q)
    (hj_comm : j ∘ₗ fN = fM ∘ₗ j) (hπ_comm : π ∘ₗ fM = fQ ∘ₗ π)
    (φ : A →+* R) (n : ℕ) (q : A) (T : ℕ → A)
    (hfM : Polynomial.aeval fM ((eichlerShimuraPoly n q T).map φ) = 0) :
    fM.charpoly = fN.charpoly * fQ.charpoly ∧
      Polynomial.aeval fN ((eichlerShimuraPoly n q T).map φ) = 0 ∧
      Polynomial.aeval fQ ((eichlerShimuraPoly n q T).map φ) = 0 := by
  refine ⟨charpoly_shortExact j π hj hπ hex fN fM fQ hj_comm hπ_comm, ?_, ?_⟩
  · have ha := Module.End.aeval_comp_of_comp_eq hj_comm.symm ((eichlerShimuraPoly n q T).map φ)
    rw [hfM, LinearMap.zero_comp] at ha
    ext v
    exact hj (by simpa using (LinearMap.congr_fun ha v).symm)
  · have ha := Module.End.aeval_comp_of_comp_eq hπ_comm.symm ((eichlerShimuraPoly n q T).map φ)
    rw [hfM, LinearMap.comp_zero] at ha
    ext x
    obtain ⟨m, rfl⟩ := hπ x
    simpa using LinearMap.congr_fun ha m

/-- If `(eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ` satisfies the Satake evaluation identity and
annihilates `f : Module.End K V`, then `f.charpoly` splits over `K`. -/
theorem splits_charpoly {A K V : Type*} [CommRing A] [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : A →+* K) (n : ℕ) (sqrtQ : A) (x : Fin n → A) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j)
    {f : Module.End K V}
    (hf : Polynomial.aeval f ((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ) = 0) :
    f.charpoly.Splits := by
  let H := (eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ
  have hH_split : H.Splits := by
    dsimp only [H]
    rw [map_evalSatake_eichlerShimuraPoly φ n sqrtQ x T hT]
    exact Polynomial.Splits.prod (fun i _ ↦ Polynomial.Splits.X_sub_C _)
  have hH_monic : H.Monic := by
    dsimp only [H]
    rw [map_evalSatake_eichlerShimuraPoly φ n sqrtQ x T hT]
    exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  exact Polynomial.Splits.of_dvd (hH_split.pow _) (hH_monic.pow _).ne_zero
    (charpoly_dvd φ n (sqrtQ ^ 2) T hf)

/-- Under the Satake evaluation identity, if `f.charpoly` splits and its root multiset equals
`m • Finset.univ.val.map β`, then `f.charpoly = H ^ m`. -/
theorem charpoly_eq_pow_of_roots {A K V : Type*} [CommRing A] [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (φ : A →+* K) (n m : ℕ) (sqrtQ : A) (x : Fin n → A)
    (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j)
    {f : Module.End K V} (hSplits : f.charpoly.Splits)
    (hroots : f.charpoly.roots =
      m • (Finset.univ.val.map fun i : Fin n ↦ φ (sqrtQ ^ (n - 1) * x i))) :
    f.charpoly = ((eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ) ^ m := by
  rw [hSplits.eq_prod_roots_of_monic f.charpoly_monic, hroots, Multiset.map_nsmul,
    Multiset.prod_nsmul, map_evalSatake_eichlerShimuraPoly φ n sqrtQ x T hT]
  congr 1
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]

/-- If `H = (eichlerShimuraPoly n q T).map φ` is monic (`T 0 = 1`), irreducible over `K`, and
annihilates `f : Module.End K V`, then `f.charpoly = H ^ m` for some `m ≤ finrank K V`. -/
theorem exists_charpoly_eq_pow_of_irreducible {A K V : Type*} [Ring A] [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (φ : A →+* K) (n : ℕ) (q : A) (T : ℕ → A)
    (hT0 : T 0 = 1) (hIrr : Irreducible ((eichlerShimuraPoly n q T).map φ))
    {f : Module.End K V} (hf : Polynomial.aeval f ((eichlerShimuraPoly n q T).map φ) = 0) :
    ∃ m : ℕ, m ≤ Module.finrank K V ∧
      f.charpoly = ((eichlerShimuraPoly n q T).map φ) ^ m := by
  let H := (eichlerShimuraPoly n q T).map φ
  have hH_monic : H.Monic := (monic_eichlerShimuraPoly n q hT0).map φ
  have hdvd : f.charpoly ∣ H ^ Module.finrank K V := charpoly_dvd φ n q T hf
  obtain ⟨m, hm, hassoc⟩ := (dvd_prime_pow hIrr.prime _).mp hdvd
  exact ⟨m, hm, Polynomial.eq_of_monic_of_associated f.charpoly_monic (hH_monic.pow m) hassoc⟩

/-- Spectral mapping for characteristic polynomials: if `f.charpoly` splits, then
`(Polynomial.aeval f p).charpoly = (f.charpoly.roots.map fun μ ↦ X - C (p.eval μ)).prod`. -/
theorem charpoly_aeval {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} (hf : f.charpoly.Splits) (p : K[X]) :
    (Polynomial.aeval f p).charpoly =
      (f.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C (p.eval μ)).prod := by
  let b := Module.Free.chooseBasis K V
  have hsplitsM : (LinearMap.toMatrix b b f).charpoly.Splits := by
    rwa [LinearMap.charpoly_toMatrix]
  rw [← LinearMap.charpoly_toMatrix _ b]
  have hmat : LinearMap.toMatrix b b (Polynomial.aeval f p) =
      Polynomial.aeval (LinearMap.toMatrix b b f) p := by
    change (LinearMap.toMatrixAlgEquiv b) (Polynomial.aeval f p) =
      Polynomial.aeval ((LinearMap.toMatrixAlgEquiv b) f) p
    exact (Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b) f p).symm
  rw [hmat, Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits hsplitsM p,
    LinearMap.charpoly_toMatrix]

/-- Spectral mapping for traces: if `f.charpoly` splits, then
`LinearMap.trace K V (Polynomial.aeval f p) = (f.charpoly.roots.map p.eval).sum`. -/
theorem trace_aeval {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {f : Module.End K V} (hf : f.charpoly.Splits) (p : K[X]) :
    LinearMap.trace K V (Polynomial.aeval f p) = (f.charpoly.roots.map p.eval).sum := by
  let b := Module.Free.chooseBasis K V
  have hsplitsM : (LinearMap.toMatrix b b f).charpoly.Splits := by
    rwa [LinearMap.charpoly_toMatrix]
  rw [LinearMap.trace_eq_matrix_trace K b]
  have hmat : LinearMap.toMatrix b b (Polynomial.aeval f p) =
      Polynomial.aeval (LinearMap.toMatrix b b f) p := by
    change (LinearMap.toMatrixAlgEquiv b) (Polynomial.aeval f p) =
      Polynomial.aeval ((LinearMap.toMatrixAlgEquiv b) f) p
    exact (Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv b) f p).symm
  rw [hmat, Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hsplitsM p,
    LinearMap.charpoly_toMatrix]

end SpectralAndExactSequences

section KottwitzSatakeWedderburn

private lemma newtonCoeff_congr {K : Type*} [Field K] {M M' : ℕ → K}
    (h : ∀ j : ℕ, 0 < j → M j = M' j) (k : ℕ) :
    TauCeti.newtonCoeff M k = TauCeti.newtonCoeff M' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [TauCeti.newtonCoeff_of_ne_zero M hk, TauCeti.newtonCoeff_of_ne_zero M' hk]
      congr 2
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha1 : a.1 < k := (Finset.mem_filter.mp ha).2
      have ha_sum : a.1 + a.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
      have ha2 : 0 < a.2 := by omega
      rw [ih a.1 ha1, h a.2 ha2]

private lemma newtonPolynomial_congr {K : Type*} [Field K] {M M' : ℕ → K}
    (h : ∀ j : ℕ, 0 < j → M j = M' j) (d : ℕ) :
    TauCeti.newtonPolynomial M d = TauCeti.newtonPolynomial M' d := by
  rw [TauCeti.newtonPolynomial_eq_monicOfCoeff, TauCeti.newtonPolynomial_eq_monicOfCoeff]
  congr 1
  ext i
  rw [newtonCoeff_congr h]

private lemma biSup_finset_insert {α ι : Type*} [CompleteLattice α] [DecidableEq ι] (k : ι)
    (S : Finset ι) (W : ι → α) :
    (⨆ i ∈ insert k S, W i) = W k ⊔ (⨆ i ∈ S, W i) := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_)
    (sup_le (le_iSup_of_le k (le_iSup (fun _ ↦ W k) (Finset.mem_insert_self k S)))
      (iSup₂_le fun i hiS ↦ le_iSup_of_le i (le_iSup (fun _ ↦ W i) (Finset.mem_insert_of_mem hiS))))
  rcases Finset.mem_insert.mp hi with rfl | hiS
  · exact le_sup_left
  · exact le_sup_of_le_right (le_iSup_of_le i (le_iSup (fun _ ↦ W i) hiS))

private lemma finrank_iSup_eq_sum_of_iSupIndep {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι]
    (W : ι → Submodule K V) (hind : iSupIndep W) :
    Module.finrank K ↥(⨆ i : ι, W i) = ∑ i : ι, Module.finrank K (W i) := by
  classical
  have hS : ∀ S : Finset ι,
      Module.finrank K ↥(⨆ i ∈ S, W i) = ∑ i ∈ S, Module.finrank K (W i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hkS ih =>
      rw [Finset.sum_insert hkS, ← ih]
      have hsup : (⨆ i ∈ insert k S, W i) = W k ⊔ (⨆ i ∈ S, W i) :=
        biSup_finset_insert k S W
      have hdisj : Disjoint (W k) (⨆ i ∈ S, W i) :=
        hind.disjoint_biSup (x := k) (y := (S : Set ι)) hkS
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W k) (⨆ i ∈ S, W i)
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
      rw [hsup, hadd]
  have htop : (⨆ i ∈ (Finset.univ : Finset ι), W i) = ⨆ i, W i := by simp
  rw [← htop]
  exact hS Finset.univ

private lemma charpoly_eq_prod_of_iSupIndep_iSup_eq_top {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype ι]
    (W : ι → Submodule K V) (hind : iSupIndep W) (htop : ⨆ i : ι, W i = ⊤)
    (F : Module.End K V) (hinv : ∀ i : ι, W i ≤ (W i).comap F) :
    F.charpoly = ∏ i : ι, (F.restrict (hinv i)).charpoly := by
  classical
  let U : Finset ι → Submodule K V := fun S ↦ ⨆ i ∈ S, W i
  have hU_inv : ∀ S : Finset ι, U S ≤ (U S).comap F := fun S ↦
    iSup₂_le fun i hi ↦ (hinv i).trans
      (Submodule.comap_mono (le_iSup_of_le i (le_iSup (fun _ ↦ W i) hi)))
  have hS_prod : ∀ S : Finset ι,
      (F.restrict (hU_inv S)).charpoly = ∏ i ∈ S, (F.restrict (hinv i)).charpoly := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      have hdeg0 : (F.restrict (hU_inv ∅)).charpoly.natDegree = 0 := by
        rw [LinearMap.charpoly_natDegree, show U ∅ = ⊥ by simp [U], finrank_bot]
      exact Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) hdeg0
    | @insert k S hkS ih =>
      rw [Finset.prod_insert hkS, ← ih]
      let U' := U (insert k S)
      have hkU : W k ≤ U' :=
        le_iSup_of_le k (le_iSup (fun _ ↦ W k) (Finset.mem_insert_self k S))
      have hSU : U S ≤ U' :=
        iSup₂_le fun j hjS ↦ le_iSup_of_le j (le_iSup (fun _ ↦ W j) (Finset.mem_insert_of_mem hjS))
      let i_k : W k →ₗ[K] U' := Submodule.inclusion hkU
      let j_S : U S →ₗ[K] U' := Submodule.inclusion hSU
      have hik_inj : Function.Injective i_k := Submodule.inclusion_injective hkU
      have hjS_inj : Function.Injective j_S := Submodule.inclusion_injective hSU
      have hdisj : Disjoint (W k) (U S) := by
        simpa [U] using hind.disjoint_biSup (x := k) (y := (S : Set ι)) hkS
      have hsup : W k ⊔ U S = U' := (biSup_finset_insert k S W).symm
      have hcompl : IsCompl (LinearMap.range j_S) (LinearMap.range i_k) := by
        rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, _⟩ ⟨⟨u, hu⟩, hu_eq⟩ ⟨⟨w, hw⟩, hw_eq⟩
          have hu_val : u = x := congrArg Subtype.val hu_eq
          have hw_val : w = x := congrArg Subtype.val hw_eq
          exact Subtype.ext
            ((Submodule.mem_bot K).mp (hdisj.symm.le_bot ⟨hu_val ▸ hu, hw_val ▸ hw⟩))
        · rintro ⟨x, hx⟩ _
          obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ hx)
          exact Submodule.mem_sup.mpr
            ⟨⟨u, hSU hu⟩, ⟨⟨u, hu⟩, rfl⟩, ⟨w, hkU hw⟩, ⟨⟨w, hw⟩, rfl⟩, add_comm _ _⟩
      let π : U' →ₗ[K] U S := LinearMap.linearProjOfIsCompl (LinearMap.range i_k) j_S hjS_inj hcompl
      have hπ_surj : Function.Surjective π := fun u ↦
        ⟨j_S u, LinearMap.linearProjOfIsCompl_apply_left (q := LinearMap.range i_k)
          (i := j_S) hjS_inj hcompl u⟩
      have hex : LinearMap.range i_k = LinearMap.ker π :=
        (LinearMap.ker_linearProjOfIsCompl (LinearMap.range i_k) j_S hjS_inj hcompl).symm
      have hπ_comm : π ∘ₗ F.restrict (hU_inv (insert k S)) = F.restrict (hU_inv S) ∘ₗ π := by
        ext ⟨x, hx⟩
        have hx' : x ∈ W k ⊔ U S := by simpa [U', hsup] using hx
        obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hx'
        have hx_eq : (⟨w + u, hx⟩ : U') = i_k ⟨w, hw⟩ + j_S ⟨u, hu⟩ := rfl
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hx_eq, map_add, map_add, map_add,
          LinearMap.linearProjOfIsCompl_apply_right' (q := LinearMap.range i_k) (i := j_S)
            hjS_inj hcompl _ ⟨⟨w, hw⟩, rfl⟩,
          LinearMap.linearProjOfIsCompl_apply_left (q := LinearMap.range i_k) (i := j_S)
            hjS_inj hcompl ⟨u, hu⟩, zero_add,
          show F.restrict (hU_inv (insert k S)) (i_k ⟨w, hw⟩) =
            i_k (F.restrict (hinv k) ⟨w, hw⟩) from rfl,
          show F.restrict (hU_inv (insert k S)) (j_S ⟨u, hu⟩) =
            j_S (F.restrict (hU_inv S) ⟨u, hu⟩) from rfl,
          LinearMap.linearProjOfIsCompl_apply_right' (q := LinearMap.range i_k) (i := j_S)
            hjS_inj hcompl _ ⟨_, rfl⟩,
          LinearMap.linearProjOfIsCompl_apply_left (q := LinearMap.range i_k) (i := j_S)
            hjS_inj hcompl, zero_add]
      exact charpoly_shortExact i_k π hik_inj hπ_surj hex
        (F.restrict (hinv k)) (F.restrict (hU_inv (insert k S))) (F.restrict (hU_inv S))
        (by ext ⟨w, hw⟩; rfl) hπ_comm
  have hU_top : U Finset.univ = ⊤ := by simpa [U] using htop
  let e : U Finset.univ ≃ₗ[K] V :=
    (LinearEquiv.ofEq (U Finset.univ) ⊤ hU_top).trans Submodule.topEquiv
  have he : e.conj (F.restrict (hU_inv Finset.univ)) = F := by
    ext v
    have hv : v ∈ U Finset.univ := hU_top.symm ▸ Submodule.mem_top
    have hpre : e.symm v = ⟨v, hv⟩ := rfl
    simp only [LinearEquiv.conj_apply_apply, hpre]; rfl
  conv_lhs => rw [← he, e.charpoly_conj]
  rw [hS_prod Finset.univ]

private lemma eigenspace_restrict_charpoly {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (F : Module.End K V) (μ : K)
    (hinv : ∀ v ∈ F.eigenspace μ, F v ∈ F.eigenspace μ := fun v hv ↦ by
      rw [Module.End.mem_eigenspace_iff.mp hv]
      exact Submodule.smul_mem _ μ hv) :
    (F.restrict hinv).charpoly =
      (Polynomial.X - Polynomial.C μ) ^ Module.finrank K (F.eigenspace μ) := by
  have hact : F.restrict hinv = μ • LinearMap.id := by
    ext ⟨v, hv⟩
    simpa using Module.End.mem_eigenspace_iff.mp hv
  rw [hact]
  let b := Module.Free.chooseBasis K (F.eigenspace μ)
  rw [← LinearMap.charpoly_toMatrix _ b]
  have hmat : LinearMap.toMatrix b b (μ • (LinearMap.id : Module.End K (F.eigenspace μ))) =
      Matrix.diagonal fun _ ↦ μ := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.diagonal_apply, Finsupp.single_apply, eq_comm]
  rw [hmat, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ,
    Module.finrank_eq_card_chooseBasisIndex]

private lemma iSup_eigenspace_eq_top_of_splits {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {F : Module.End K V}
    (hss : F.IsSemisimple) (hsplit : F.charpoly.Splits) :
    ⨆ μ : K, F.eigenspace μ = ⊤ := by
  let W : Submodule K V := ⨆ μ : K, F.eigenspace μ
  have hW_inv : W ∈ F.invtSubmodule := by
    change W ≤ W.comap F
    refine iSup_le fun μ ↦ ?_
    have hμ : F.eigenspace μ ≤ (F.eigenspace μ).comap F := fun v hv ↦ by
      rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff.mp hv]
      exact Submodule.smul_mem _ μ hv
    exact hμ.trans (Submodule.comap_mono (le_iSup F.eigenspace μ))
  obtain ⟨U, hU_inv, hcompl⟩ := (Module.End.isSemisimple_iff.mp hss) W hW_inv
  by_cases hU : U = ⊥
  · rw [← hcompl.sup_eq_top, hU, sup_bot_eq]
  · exfalso
    have _ : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
    have hpos : 0 < Module.finrank K U := Module.finrank_pos
    have hFU_inv : U ≤ U.comap F := hU_inv
    let FU : Module.End K U := F.restrict hFU_inv
    have hU_dvd : FU.charpoly ∣ F.charpoly :=
      ⟨(U.mapQ U F hFU_inv).charpoly,
        LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U F hFU_inv⟩
    have hU_split : FU.charpoly.Splits :=
      Polynomial.Splits.of_dvd hsplit F.charpoly_monic.ne_zero hU_dvd
    have hcards : 0 < FU.charpoly.roots.card := by
      rw [← hU_split.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
      exact hpos
    obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp hcards
    have heigU : FU.HasEigenvalue μ :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly FU μ).mpr (Polynomial.isRoot_of_mem_roots hμ)
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heigU
    obtain ⟨⟨u, huU⟩, hu_mem, hu_ne⟩ := heigU
    have hu_ne0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
    have hu_eig : u ∈ F.eigenspace μ := by
      rw [Module.End.mem_eigenspace_iff]
      have hμu := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu_mem)
      simpa [FU] using hμu
    have huW : u ∈ W := Submodule.mem_iSup_of_mem μ hu_eig
    have hbot : u ∈ W ⊓ U := ⟨huW, huU⟩
    rw [hcompl.disjoint.eq_bot] at hbot
    exact hu_ne0 ((Submodule.mem_bot K).mp hbot)

private lemma squarefree_prod_X_sub_C {K ι : Type*} [Field K] [Fintype ι] {β : ι → K}
    (hβ : Function.Injective β) :
    Squarefree (∏ i : ι, (Polynomial.X - Polynomial.C (β i))) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun i _ j _ hij ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hβ.ne hij)))).isRelPrime)
    (fun i _ ↦ (Polynomial.irreducible_X_sub_C (β i)).squarefree)

private lemma eigenspace_iSup_eq_top_of_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {n m : ℕ} (F : Module.End K V) {β : Fin n → K}
    (hβ : Function.Injective β) (hdim : Module.finrank K V = m * n)
    (hdim_eig : ∀ i : Fin n, Module.finrank K (F.eigenspace (β i)) = m) :
    iSupIndep (fun i : Fin n ↦ F.eigenspace (β i)) ∧
      ⨆ i : Fin n, F.eigenspace (β i) = ⊤ := by
  have hind : iSupIndep (fun i : Fin n ↦ F.eigenspace (β i)) := F.eigenspaces_iSupIndep.comp hβ
  have hfin : Module.finrank K ↥(⨆ i : Fin n, F.eigenspace (β i)) = Module.finrank K V := by
    rw [finrank_iSup_eq_sum_of_iSupIndep _ hind, hdim]; simp [hdim_eig, mul_comm]
  exact ⟨hind, Submodule.eq_top_of_finrank_eq hfin⟩

/-- **Kottwitz 4-way equivalence** for operators with characteristic polynomial equal to a power of
the Eichler–Shimura congruence polynomial over a characteristic-zero field. -/
theorem kottwitz_eichlerShimura_tfae {A K V : Type*} [CommRing A] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (φ : A →+* K) (n m : ℕ)
    (sqrtQ : A) (x : Fin n → A) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j)
    (hdim : Module.finrank K V = m * n) (F : Module.End K V) :
    let β : Fin n → K := fun i ↦ φ (sqrtQ ^ (n - 1) * x i)
    let H : K[X] := (eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ
    List.TFAE
      [ F.charpoly = H ^ m
      , ∀ j : ℕ, 0 < j → LinearMap.trace K V (F ^ j) = (m : K) * ∑ i : Fin n, β i ^ j
      , F.charpoly.Splits ∧ F.charpoly.roots = m • (Finset.univ.val.map β)
      , LinearMap.projectiveCharpolyRev F = (H ^ m).reverse ∧
          TauCeti.newtonPolynomial (fun j : ℕ ↦ LinearMap.trace K V (F ^ j))
            (Module.finrank K V) = H ^ m ] := by
  intro β H
  have hH_prod : H = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) :=
    map_evalSatake_eichlerShimuraPoly φ n sqrtQ x T hT
  have hH_splits : H.Splits :=
    hH_prod ▸ Polynomial.Splits.prod (fun i _ ↦ Polynomial.Splits.X_sub_C _)
  have hH_roots : H.roots = Finset.univ.val.map β := by
    have hm : (Finset.univ.val.map fun i : Fin n ↦ Polynomial.X - Polynomial.C (β i)) =
        (Finset.univ.val.map β).map fun t : K ↦ Polynomial.X - Polynomial.C t := by
      simp [Function.comp_def]
    rw [hH_prod, Finset.prod_eq_multiset_prod, hm]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  let D : Module.End K (Fin m × Fin n → K) :=
    { toFun v p := β p.2 * v p
      map_add' _ _ := funext fun p ↦ mul_add _ _ _
      map_smul' _ _ := funext fun p ↦ by simp [mul_left_comm] }
  let bD := Pi.basisFun K (Fin m × Fin n)
  have hD1 : ∀ p : Fin m × Fin n, D (bD p) = β p.2 • bD p := fun p ↦ by
    ext q; by_cases hq : q = p <;> simp [D, bD, hq]
  have hD_pow : ∀ (j : ℕ) (p : Fin m × Fin n), (D ^ j) (bD p) = β p.2 ^ j • bD p := by
    intro j; induction j with
    | zero => intro p; simp
    | succ j ih =>
      intro p; rw [pow_succ', mul_apply_eq_comp, ih p, map_smul, hD1 p, smul_smul, mul_comm,
        ← pow_succ']
  have hD_mat_pow : ∀ j : ℕ, LinearMap.toMatrix bD bD (D ^ j) =
      Matrix.diagonal (fun p : Fin m × Fin n ↦ β p.2 ^ j) := fun j ↦ by
    ext q p; rw [LinearMap.toMatrix_apply, hD_pow j p]; by_cases hqp : q = p <;> simp [bD, hqp]
  have hD_char : D.charpoly = H ^ m := by
    rw [← LinearMap.charpoly_toMatrix D bD, ← pow_one D, hD_mat_pow 1]
    simp only [pow_one, Matrix.charpoly_diagonal, Fintype.prod_prod_type, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hH_prod]
  have hD_trace : ∀ j : ℕ,
      LinearMap.trace K (Fin m × Fin n → K) (D ^ j) = (m : K) * ∑ i : Fin n, β i ^ j := fun j ↦ by
    rw [LinearMap.trace_eq_matrix_trace K bD, hD_mat_pow j, Matrix.trace_diagonal]
    simp [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfin : Module.finrank K V = Module.finrank K (Fin m × Fin n → K) := by
    rw [hdim, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  tfae_have 1 ↔ 2 := by
    rw [← hD_char, LinearMap.charpoly_eq_iff_trace_pow_eq hfin]; simp only [hD_trace]
  tfae_have 1 → 3 := fun h1 ↦ h1 ▸ ⟨hH_splits.pow m, by rw [Polynomial.roots_pow, hH_roots]⟩
  tfae_have 3 → 1 := fun ⟨hs, hr⟩ ↦ charpoly_eq_pow_of_roots φ n m sqrtQ x T hT hs hr
  tfae_have 1 → 4 := by
    intro h1
    refine ⟨by rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, h1], ?_⟩
    let s : Multiset K := m • (Finset.univ.val.map β)
    have hs_card : s.card = Module.finrank K V := by simp [s, hdim]
    have hs_pow : ∀ j : ℕ, 0 < j → LinearMap.trace K V (F ^ j) = (s.map (· ^ j)).sum := by
      intro j hj; rw [tfae_1_iff_2.mp h1 j hj]
      simp [s, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, Finset.sum_eq_multiset_sum,
        Function.comp_def]
    rw [newtonPolynomial_congr hs_pow, ← hs_card, TauCeti.newtonPolynomial_sum_map_pow s]
    simp [s, Multiset.map_nsmul, Multiset.prod_nsmul, hH_prod, Finset.prod_eq_multiset_prod,
      Function.comp_def]
  tfae_have 4 → 2 := by
    intro ⟨hrev, _⟩ j hj
    let bF := Module.Free.chooseBasis K V
    have hmat_rev : (LinearMap.toMatrix bF bF F).charpolyRev =
        (LinearMap.toMatrix bD bD D).charpolyRev := by
      rw [← LinearMap.projectiveCharpolyRev_eq_charpolyRev bF F,
        ← LinearMap.projectiveCharpolyRev_eq_charpolyRev bD D,
        LinearMap.projectiveCharpolyRev_eq_reverse_charpoly D, hD_char, hrev]
    rw [LinearMap.trace_eq_matrix_trace K bF, ← LinearMap.toMatrix_pow,
      Matrix.trace_pow_eq_of_charpolyRev_eq hmat_rev hj, LinearMap.toMatrix_pow,
      ← LinearMap.trace_eq_matrix_trace K bD, hD_trace j]
  tfae_finish

/-- **Distinct-eigenvalue Kottwitz equivalence**: assuming additionally `Function.Injective β`,
semisimple matching of characteristic polynomial, trace power sums, Eichler–Shimura annihilation
with exact eigenspace dimensions, and semisimple eigenvalue/dimension structure are equivalent. -/
theorem kottwitz_eichlerShimura_distinct_tfae {A K V : Type*} [CommRing A] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (φ : A →+* K) (n m : ℕ)
    (sqrtQ : A) (x : Fin n → A) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j)
    (hdim : Module.finrank K V = m * n)
    (hβ : Function.Injective (fun i : Fin n ↦ φ (sqrtQ ^ (n - 1) * x i)))
    (F : Module.End K V) :
    let β : Fin n → K := fun i ↦ φ (sqrtQ ^ (n - 1) * x i)
    let H : K[X] := (eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ
    List.TFAE
      [ F.IsSemisimple ∧ F.charpoly = H ^ m
      , F.IsSemisimple ∧
          ∀ j : ℕ, 0 < j → LinearMap.trace K V (F ^ j) = (m : K) * ∑ i : Fin n, β i ^ j
      , Polynomial.aeval F H = 0 ∧ ∀ i : Fin n, Module.finrank K (F.eigenspace (β i)) = m
      , F.IsSemisimple ∧ (∀ μ : K, F.HasEigenvalue μ → ∃ i : Fin n, β i = μ) ∧
          ∀ i : Fin n, Module.finrank K (F.eigenspace (β i)) = m ] := by
  classical
  intro β H
  have hH_prod : H = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) :=
    map_evalSatake_eichlerShimuraPoly φ n sqrtQ x T hT
  have hH_sqf : Squarefree H := hH_prod ▸ squarefree_prod_X_sub_C hβ
  have hH_splits : H.Splits :=
    hH_prod ▸ Polynomial.Splits.prod (fun i _ ↦ Polynomial.Splits.X_sub_C _)
  have hinv : ∀ i : Fin n, F.eigenspace (β i) ≤ (F.eigenspace (β i)).comap F :=
    fun i v hv ↦ by
      rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff.mp hv]
      exact Submodule.smul_mem _ (β i) hv
  tfae_have 1 ↔ 2 := by
    have h12 := (kottwitz_eichlerShimura_tfae φ n m sqrtQ x T hT hdim F).out 1 2
    exact ⟨fun ⟨hss, h1⟩ ↦ ⟨hss, h12.mp h1⟩, fun ⟨hss, h2⟩ ↦ ⟨hss, h12.mpr h2⟩⟩
  tfae_have 1 → 4 := by
    intro ⟨hss, h1⟩
    have hsup : ⨆ μ : K, F.eigenspace μ = ⊤ :=
      iSup_eigenspace_eq_top_of_splits hss (h1 ▸ hH_splits.pow m)
    have heig : ∀ μ : K, F.HasEigenvalue μ → ∃ i : Fin n, β i = μ := by
      intro μ hμ
      have hm_ne : m ≠ 0 := by
        intro hm0; subst hm0
        have _ : Subsingleton V := Module.finrank_zero_iff.mp (by rw [hdim, zero_mul])
        exact Module.End.hasEigenvalue_iff.mp hμ (Subsingleton.elim _ ⊥)
      have hrootH : H.eval μ = 0 := (pow_eq_zero_iff hm_ne).mp
        (by simpa [h1] using (Module.End.hasEigenvalue_iff_isRoot_charpoly F μ).mp hμ)
      rw [hH_prod, Polynomial.eval_prod] at hrootH
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hrootH
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
      exact ⟨i, hi.symm⟩
    have hsup_β : ⨆ i : Fin n, F.eigenspace (β i) = ⊤ := by
      rw [← hsup]
      refine le_antisymm (iSup_le fun i ↦ le_iSup F.eigenspace (β i)) (iSup_le fun μ ↦ ?_)
      by_cases hμ : F.HasEigenvalue μ
      · obtain ⟨i, rfl⟩ := heig μ hμ; exact le_iSup (fun j ↦ F.eigenspace (β j)) i
      · rw [not_not.mp fun hne ↦ hμ (Module.End.hasEigenvalue_iff.mpr hne)]; exact bot_le
    have hF_prod : F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (β i)) ^
        Module.finrank K (F.eigenspace (β i)) := by
      rw [charpoly_eq_prod_of_iSupIndep_iSup_eq_top _ (F.eigenspaces_iSupIndep.comp hβ) hsup_β F
        hinv]
      exact Finset.prod_congr rfl fun i _ ↦ eigenspace_restrict_charpoly F (β i) (hinv i)
    have hroots_F : F.charpoly.roots =
        ∑ i : Fin n, Module.finrank K (F.eigenspace (β i)) • {β i} := by
      rw [hF_prod, Polynomial.roots_prod]
      · exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C]
      · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
          ((Polynomial.monic_X_sub_C (β i)).pow _).ne_zero
    have h13 := (kottwitz_eichlerShimura_tfae φ n m sqrtQ x T hT hdim F).out 1 3
    refine ⟨hss, heig, fun i ↦ ?_⟩
    have hcnt := congrArg (Multiset.count (β i)) (hroots_F.symm.trans (h13.mp h1).2)
    simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton] at hcnt
    have hL : (∑ j : Fin n, Module.finrank K (F.eigenspace (β j)) *
        (if β i = β j then 1 else 0)) = Module.finrank K (F.eigenspace (β i)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : β i ≠ β j := fun h ↦ hji (hβ h).symm
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hR : Multiset.count (β i) (Finset.univ.val.map β) = 1 := by
      rw [Multiset.count_map_eq_count' β _ hβ]
      exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)
    rwa [hL, hR, mul_one] at hcnt
  tfae_have 4 → 3 := by
    intro ⟨_, _, hdim_eig⟩
    refine ⟨?_, hdim_eig⟩
    have ⟨_, hsup_β⟩ := eigenspace_iSup_eq_top_of_finrank F hβ hdim hdim_eig
    have hle : ⨆ i : Fin n, F.eigenspace (β i) ≤ LinearMap.ker (Polynomial.aeval F H) := by
      refine iSup_le fun i w hw ↦ ?_
      have hev : H.eval (β i) = 0 := by
        rw [hH_prod, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [LinearMap.mem_ker,
        Module.End.aeval_apply_of_mem_apply_eq_smul (Module.End.mem_eigenspace_iff.mp hw),
        hev, zero_smul]
    rwa [hsup_β, top_le_iff, LinearMap.ker_eq_top] at hle
  tfae_have 3 → 1 := by
    intro ⟨haeval, hdim_eig⟩
    have ⟨hind, hsup_β⟩ := eigenspace_iSup_eq_top_of_finrank F hβ hdim hdim_eig
    refine ⟨Module.End.isSemisimple_of_squarefree_aeval_eq_zero hH_sqf haeval, ?_⟩
    rw [charpoly_eq_prod_of_iSupIndep_iSup_eq_top _ hind hsup_β F hinv, hH_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [eigenspace_restrict_charpoly F (β i) (hinv i), hdim_eig i]
  tfae_finish

/-- **Multiplicity-one Kottwitz equivalence**: when `Module.finrank K V = n` (`m = 1`) and
`β : Fin n → K` is injective, `F.charpoly = H` and trace power sums automatically imply
semisimplicity and Eichler–Shimura annihilation. -/
theorem kottwitz_eichlerShimura_multiplicityOne_tfae {A K V : Type*} [CommRing A] [Field K]
    [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (φ : A →+* K) (n : ℕ)
    (sqrtQ : A) (x : Fin n → A) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j)
    (hdim : Module.finrank K V = n)
    (hβ : Function.Injective (fun i : Fin n ↦ φ (sqrtQ ^ (n - 1) * x i)))
    (F : Module.End K V) :
    let β : Fin n → K := fun i ↦ φ (sqrtQ ^ (n - 1) * x i)
    let H : K[X] := (eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ
    List.TFAE
      [ F.charpoly = H
      , ∀ j : ℕ, 0 < j → LinearMap.trace K V (F ^ j) = ∑ i : Fin n, β i ^ j
      , Polynomial.aeval F H = 0 ∧ ∀ i : Fin n, Module.finrank K (F.eigenspace (β i)) = 1
      , F.IsSemisimple ∧ (∀ μ : K, F.HasEigenvalue μ → ∃ i : Fin n, β i = μ) ∧
          ∀ i : Fin n, Module.finrank K (F.eigenspace (β i)) = 1 ] := by
  intro β H
  have hH_sqf : Squarefree H := by
    dsimp only [H]
    rw [map_evalSatake_eichlerShimuraPoly φ n sqrtQ x T hT]
    exact squarefree_prod_X_sub_C hβ
  have hdim1 : Module.finrank K V = 1 * n := by simpa using hdim
  have hdt := kottwitz_eichlerShimura_distinct_tfae φ n 1 sqrtQ x T hT hdim1 hβ F
  have h1_ss : F.charpoly = H → F.IsSemisimple := fun h1 ↦
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hH_sqf
      (by rw [← h1, LinearMap.aeval_self_charpoly])
  have ht12 := (kottwitz_eichlerShimura_tfae φ n 1 sqrtQ x T hT hdim1 F).out 1 2
  simp only [pow_one, Nat.cast_one, one_mul] at ht12
  have hdt14 := hdt.out 1 4
  have hdt43 := hdt.out 4 3
  have hdt31 := hdt.out 3 1
  tfae_have 1 ↔ 2 := ht12
  tfae_have 1 → 4 := fun h1 ↦ hdt14.mp ⟨h1_ss h1, by simpa using h1⟩
  tfae_have 4 → 3 := hdt43.mp
  tfae_have 3 → 1 := fun h3 ↦ by simpa using (hdt31.mp h3).2
  tfae_finish

/-- The Frobenius endomorphism `unramifiedSatakeRep χ μ d Φ` of the diagonal unramified
representation has characteristic polynomial equal to `(eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ`
whenever `d Φ = Multiplicative.ofAdd 1` and `(χ (μ i) : K) = φ (sqrtQ ^ (n - 1) * x i)`. -/
theorem charpoly_unramifiedSatakeRep {A K Λ Γ : Type*} [CommRing A] [CommRing K] [Monoid Λ]
    [Group Γ] (φ : A →+* K) (n : ℕ) (sqrtQ : A) (x : Fin n → A) (T : ℕ → A)
    (hT : ∀ j ≤ n, T j = sqrtQ ^ (j * (n - j)) * (Finset.univ.val.map x).esymm j)
    (χ : Λ →* Kˣ) (μ : Fin n → Λ) (d : Γ →* Multiplicative ℤ) {Φ : Γ}
    (hΦ : d Φ = Multiplicative.ofAdd 1)
    (hχ : ∀ i : Fin n, (χ (μ i) : K) = φ (sqrtQ ^ (n - 1) * x i)) :
    (HeckeCosetModule.unramifiedSatakeRep χ μ d Φ).charpoly =
      (eichlerShimuraPoly n (sqrtQ ^ 2) T).map φ := by
  let b := Pi.basisFun K (Fin n)
  rw [← LinearMap.charpoly_toMatrix _ b]
  have hmat : LinearMap.toMatrix b b (HeckeCosetModule.unramifiedSatakeRep χ μ d Φ) =
      Matrix.diagonal (fun i : Fin n ↦ φ (sqrtQ ^ (n - 1) * x i)) := by
    ext j i
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Matrix.diagonal_apply]
    change HeckeCosetModule.unramifiedSatakeRep χ μ d Φ (Pi.single i (1 : K)) j = _
    rw [HeckeCosetModule.unramifiedSatakeRep_apply, hΦ]
    simp only [toAdd_ofAdd, zpow_one, hχ]
    by_cases hij : j = i <;> simp [hij]
  rw [hmat, Matrix.charpoly_diagonal, map_evalSatake_eichlerShimuraPoly φ n sqrtQ x T hT]

/-- Central idempotent attached to the `i`-th simple block of a Wedderburn algebra presentation
`P` of a semisimple `K`-algebra `A`. -/
@[expose] noncomputable def wedderburnCentralIdempotent {K A : Type*} [Field K] [Ring A]
    [Algebra K A] (P : TauCeti.WedderburnAlgebraPresentation K A) (i : Fin P.blockCount) : A :=
  P.equiv.symm (Pi.single i 1)

theorem wedderburnCentralIdempotent_def {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (P : TauCeti.WedderburnAlgebraPresentation K A) (i : Fin P.blockCount) :
    wedderburnCentralIdempotent P i = P.equiv.symm (Pi.single i 1) :=
  rfl

/-- Each Wedderburn central-idempotent constituent subspace
`LinearMap.range (Algebra.lsmul K K V (wedderburnCentralIdempotent P i))` is invariant under every
`A`-linear endomorphism `F : Module.End A V`. -/
theorem wedderburnBlock_invariant {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    (P : TauCeti.WedderburnAlgebraPresentation K A) [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] (F : Module.End A V) (i : Fin P.blockCount) :
    LinearMap.range (Algebra.lsmul K K V (wedderburnCentralIdempotent P i)) ≤
      (LinearMap.range (Algebra.lsmul K K V (wedderburnCentralIdempotent P i))).comap
        (F.restrictScalars K) := by
  rintro _ ⟨w, rfl⟩; exact ⟨F w, by simp [Algebra.lsmul_apply]⟩

/-- **Wedderburn block-product factorization of characteristic polynomials**: for a semisimple
`K`-algebra `A` with Wedderburn presentation
`P := IsSemisimpleRing.wedderburnAlgebraPresentation K A` and any `A`-linear endomorphism
`F : Module.End A V` on a `K`-finite-dimensional `A`-module `V`,
`(F.restrictScalars K).charpoly` factors over `i : Fin P.blockCount` as the product of the
characteristic polynomials on the central-idempotent constituents
`LinearMap.range (Algebra.lsmul K K V (P.equiv.symm (Pi.single i 1)))`. -/
theorem wedderburn_charpoly_block_prod {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [IsSemisimpleRing A] [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [FiniteDimensional K V] (F : Module.End A V) :
    let P := IsSemisimpleRing.wedderburnAlgebraPresentation K A
    (F.restrictScalars K).charpoly =
      ∏ i : Fin P.blockCount,
        ((F.restrictScalars K).restrict (wedderburnBlock_invariant P F i)).charpoly := by
  intro P
  let e : Fin P.blockCount → A := wedderburnCentralIdempotent P
  let W : Fin P.blockCount → Submodule K V := fun i ↦ LinearMap.range (Algebra.lsmul K K V (e i))
  have he_idem : ∀ i : Fin P.blockCount, e i * e i = e i := fun i ↦ P.equiv.injective (by
    simp only [e, wedderburnCentralIdempotent_def, map_mul, AlgEquiv.apply_symm_apply]
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk])
  have he_orth : ∀ i j : Fin P.blockCount, i ≠ j → e i * e j = 0 := fun i j hij ↦
    P.equiv.injective (by
      simp only [e, wedderburnCentralIdempotent_def, map_mul, AlgEquiv.apply_symm_apply, map_zero]
      ext k r c; by_cases hki : k = i <;> simp [hki, hij])
  have he_sum : ∑ i : Fin P.blockCount, e i = 1 := P.equiv.injective (by
    simp only [e, wedderburnCentralIdempotent_def, map_sum, AlgEquiv.apply_symm_apply, map_one]
    ext k r c; simp only [Finset.sum_apply, Pi.one_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk)
  have hmem_iff : ∀ (i : Fin P.blockCount) (v : V), v ∈ W i ↔ e i • v = v := fun i v ↦
    ⟨fun ⟨w, hw⟩ ↦ hw ▸ by simp [Algebra.lsmul_apply, ← mul_smul, he_idem i],
      fun hv ↦ ⟨v, by simpa [Algebra.lsmul_apply] using hv⟩⟩
  have hind : iSupIndep W := by
    rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro v hv1 hv2
    have hker : ⨆ (j) (_ : j ≠ i), W j ≤ LinearMap.ker (Algebra.lsmul K K V (e i)) :=
      iSup₂_le fun j hji u hu ↦ by
        rw [LinearMap.mem_ker, Algebra.lsmul_apply, ← (hmem_iff j u).mp hu, ← mul_smul,
          he_orth i j hji.symm, zero_smul]
    simpa [Algebra.lsmul_apply, (hmem_iff i v).mp hv1] using LinearMap.mem_ker.mp (hker hv2)
  have htop : ⨆ i : Fin P.blockCount, W i = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [show v = ∑ i : Fin P.blockCount, e i • v by rw [← Finset.sum_smul, he_sum, one_smul]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨v, rfl⟩
  exact charpoly_eq_prod_of_iSupIndep_iSup_eq_top W hind htop (F.restrictScalars K)
    (wedderburnBlock_invariant P F)

/-- When a semisimple `K`-algebra `A` is simple (`blockCount = 1`), `(F.restrictScalars K).charpoly`
equals the characteristic polynomial on the unique Wedderburn constituent. -/
theorem wedderburn_charpoly_single_block {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [IsSemisimpleRing A] [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [FiniteDimensional K V] (F : Module.End A V)
    (h1 : (IsSemisimpleRing.wedderburnAlgebraPresentation K A).blockCount = 1) :
    let P := IsSemisimpleRing.wedderburnAlgebraPresentation K A
    let i₀ : Fin P.blockCount := ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one h1.symm⟩
    LinearMap.range (Algebra.lsmul K K V (wedderburnCentralIdempotent P i₀)) = ⊤ ∧
      (F.restrictScalars K).charpoly =
        ((F.restrictScalars K).restrict (wedderburnBlock_invariant P F i₀)).charpoly := by
  intro P i₀
  have hsub : Subsingleton (Fin P.blockCount) := ⟨fun a b ↦ Fin.ext (by
    have ha : (a : ℕ) < 1 := h1 ▸ a.isLt; have hb : (b : ℕ) < 1 := h1 ▸ b.isLt; omega)⟩
  have hid : wedderburnCentralIdempotent P i₀ = 1 := P.equiv.injective (by
    simp only [wedderburnCentralIdempotent_def, AlgEquiv.apply_symm_apply, map_one]
    ext j; have hj := Subsingleton.elim j i₀; subst hj; simp)
  refine ⟨by rw [hid, eq_top_iff]; exact fun v _ ↦ ⟨v, by simp⟩, ?_⟩
  rw [wedderburn_charpoly_block_prod F, Finset.prod_eq_single i₀]
  · intro j _ hji; exact absurd (Subsingleton.elim j i₀) hji
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

end KottwitzSatakeWedderburn

end AlgebraicGeometry.EichlerShimura
