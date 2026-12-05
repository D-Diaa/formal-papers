module

public import PaperLib.LinearAlgebra.Jordan.RealJordan.Blocks
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Real Jordan Normal Form and Invariant Spectral Block Projections

Existence of the real Jordan normal form for arbitrary real square matrices over `ℝ`, determinant
modulus consequences, invariant spectral block projections onto the expansive, unimodular, and
contractive block subspaces, and asymptotic decay along negative powers on the expansive subspace.

## Main definitions

* `PaperLib.Matrix.realBlockFilterProj`, `PaperLib.Matrix.realBlockExpansiveProj`,
  `PaperLib.Matrix.realBlockUnimodularProj`, `PaperLib.Matrix.realBlockContractiveProj`.

## Main results

* `PaperLib.Matrix.exists_realJordanForm`, `PaperLib.Matrix.exists_realJordanForm_gl`,
  `PaperLib.Matrix.realBlockDiag_modulus_pos_of_det_ne_zero`,
  `PaperLib.Matrix.exists_modulus_ge_one_of_one_le_abs_det`.
* `PaperLib.Matrix.realBlockExpansiveProj_add_unimodularProj_add_contractiveProj`,
  `PaperLib.Matrix.tendsto_norm_realBlockExpansiveProj_inv_pow`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2012),
  doi:10.1017/cbo9781139020411.
* L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  7, Springer (2001), doi:10.1007/978-1-4613-0003-8.
* M. W. Hirsch, S. Smale, and R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press (2013), doi:10.1016/c2009-0-61160-0.
-/

public section

open Filter Matrix
open scoped Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Real Jordan normal form existence and determinant-modulus corollaries -/

section RealJordanExistence

private def ofRealVec {m : ℕ} (v : Fin m → ℝ) : Fin m → ℂ := fun r ↦ (v r : ℂ)

private def reVec {m : ℕ} (u : Fin m → ℂ) : Fin m → ℝ := fun r ↦ (u r).re

private def imVec {m : ℕ} (u : Fin m → ℂ) : Fin m → ℝ := fun r ↦ (u r).im

private def conjVec {m : ℕ} (u : Fin m → ℂ) : Fin m → ℂ := fun r ↦ star (u r)

private abbrev complexEnd {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Module.End ℂ (Fin m → ℂ) :=
  (M.map Complex.ofRealHom).toLin'

private abbrev realEnd {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Module.End ℝ (Fin m → ℝ) :=
  M.toLin'

private lemma ofRealVec_reVec_eq {m : ℕ} (u : Fin m → ℂ) :
    ofRealVec (reVec u) = (2 : ℂ)⁻¹ • (u + conjVec u) := by
  ext r; apply Complex.ext <;> simp [ofRealVec, reVec, conjVec]; ring

private lemma ofRealVec_imVec_eq {m : ℕ} (u : Fin m → ℂ) :
    ofRealVec (imVec u) = (-(Complex.I / 2)) • (u - conjVec u) := by
  ext r; apply Complex.ext <;> simp [ofRealVec, imVec, conjVec]; ring

private lemma mem_maxGenEigenspace_of_intertwine {K L V W : Type*} [CommRing K] [CommRing L]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module L W]
    (φ : V → W) (f : Module.End K V) (g : Module.End L W) (μ : K) (ν : L)
    (h0 : φ 0 = 0) (h : ∀ x, φ ((f - μ • 1) x) = (g - ν • 1) (φ x))
    {v : V} (hv : v ∈ f.maxGenEigenspace μ) : φ v ∈ g.maxGenEigenspace ν := by
  have hpow : ∀ (k : ℕ) (x : V), φ (((f - μ • 1) ^ k) x) = ((g - ν • 1) ^ k) (φ x) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, h, ih]
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f μ v).mp hv
  exact (Module.End.mem_maxGenEigenspace g ν (φ v)).mpr ⟨k, by rw [← hpow k v, hk, h0]⟩

private lemma conjVec_mem_maxGenEigenspace {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (μ : ℂ)
    {u : Fin m → ℂ} (hu : u ∈ (complexEnd M).maxGenEigenspace μ) :
    conjVec u ∈ (complexEnd M).maxGenEigenspace (star μ) :=
  mem_maxGenEigenspace_of_intertwine conjVec (complexEnd M) (complexEnd M) μ (star μ)
    (by ext r; simp [conjVec])
    (fun w ↦ by
      simp only [LinearMap.sub_apply, complexEnd, Matrix.toLin'_apply, LinearMap.smul_apply,
        one_apply_eq_self]
      ext r; simp [conjVec, Matrix.mulVec, dotProduct]) hu

private lemma exists_rev_jordanChain {K : Type*} [Field K] {m : ℕ}
    (f : Module.End K (Fin m → K)) (μ : K) :
    ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ) (u : ∀ i : ι, Fin (len i) → Fin m → K),
      (∀ i, 0 < len i) ∧
      (∀ i j, f (u i j) = μ • u i j + if h : 0 < j.1 then u i ⟨j.1 - 1, by omega⟩ else 0) ∧
      (∀ i j, u i j ∈ f.maxGenEigenspace μ) ∧
      LinearIndependent K (fun p : Σ i : ι, Fin (len i) ↦ u p.1 p.2) ∧
      Submodule.span K (Set.range fun p : Σ i : ι, Fin (len i) ↦ u p.1 p.2) =
        f.maxGenEigenspace μ := by
  let V := f.maxGenEigenspace μ
  have hmaps : ∀ x ∈ V, (f - algebraMap K (Module.End K (Fin m → K)) μ) x ∈ V :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ
  obtain ⟨ι, hfin, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis
    (Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ hmaps)
  let rev (i : ι) : Fin (c.len i) ≃ Fin (c.len i) :=
    { toFun j := ⟨c.len i - 1 - j.1, by omega⟩, invFun j := ⟨c.len i - 1 - j.1, by omega⟩
      left_inv j := Fin.ext (by dsimp; omega), right_inv j := Fin.ext (by dsimp; omega) }
  let u : ∀ i : ι, Fin (c.len i) → Fin m → K := fun i j ↦ (c.basis ⟨i, rev i j⟩).val
  refine ⟨ι, hfin, c.len, u, c.len_pos, ?_, fun i j ↦ (c.basis ⟨i, rev i j⟩).2,
    (c.basis.linearIndependent.comp (Equiv.sigmaCongrRight rev)
      (Equiv.sigmaCongrRight rev).injective).map' V.subtype V.ker_subtype, ?_⟩
  · intro i j
    have hval := congrArg Subtype.val (c.apply_basis i (rev i j))
    have hcond : ((rev i j : ℕ) + 1 < c.len i) ↔ 0 < j.1 := by dsimp [rev]; omega
    by_cases hj : 0 < j.1
    · have hj' := hcond.mpr hj
      rw [dite_eq_left_of_eq_true (eq_true hj'),
        show (⟨(rev i j : ℕ) + 1, hj'⟩ : Fin (c.len i)) = rev i ⟨j.1 - 1, by omega⟩ from
          Fin.ext (by dsimp [rev]; omega)] at hval
      rw [dite_eq_left_of_eq_true (eq_true hj)]; exact sub_eq_iff_eq_add'.mp hval
    · rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ hj (hcond.mp h)))] at hval
      rw [dite_eq_right_of_eq_false (eq_false hj), add_zero]; exact sub_eq_zero.mp hval
  · refine le_antisymm
      (Submodule.span_le.mpr fun _ ⟨⟨i, j⟩, h⟩ ↦ h ▸ (c.basis ⟨i, rev i j⟩).2) fun v hv ↦ ?_
    have hv_eq := congrArg Subtype.val (c.basis.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hv_eq
    rw [← hv_eq, ← (Equiv.sigmaCongrRight rev).sum_comp]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

private lemma sum_fin_two_term {n : ℕ} {V : Type*} [AddCommMonoid V]
    (p : Fin n) (A B : Fin n → V) :
    (∑ q : Fin n, if q = p then A q else if p.1 = q.1 + 1 then B q else 0) =
      A p + if h : 0 < p.1 then B ⟨p.1 - 1, by omega⟩ else 0 := by
  by_cases hp : 0 < p.1
  · let prev : Fin n := ⟨p.1 - 1, by omega⟩
    have hne : prev ≠ p := fun h ↦ by have := congrArg Fin.val h; dsimp [prev] at this; omega
    rw [dite_eq_left_of_eq_true (eq_true hp), ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ prev⟩),
      Finset.sum_eq_zero, add_zero]
    · simp only [↓reduceIte, hne, show p.1 = prev.1 + 1 by dsimp [prev]; omega]; rfl
    · intro q hq
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1,
        show p.1 ≠ q.1 + 1 from fun heq ↦
          (Finset.mem_erase.mp hq).1 (Fin.ext (by dsimp [prev]; omega))]
  · rw [dite_eq_right_of_eq_false (eq_false hp), add_zero, Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [hqp, show p.1 ≠ q.1 + 1 by omega]
    · exact fun h ↦ absurd (Finset.mem_univ p) h

private lemma sum_realJordanBlockOne_col {m n : ℕ} (lam : ℝ) (v : Fin n → Fin m → ℝ) (j : Fin n) :
    (∑ q : Fin n, realJordanBlockOne lam n q j • v q) =
      lam • v j + if h : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else 0 := by
  simpa only [realJordanBlockOne_apply, ite_smul, one_smul, zero_smul] using
    sum_fin_two_term j (fun q ↦ lam • v q) v

private def pairFinEquiv (l : ℕ) : Fin l × Fin 2 ≃ Fin (2 * l) where
  toFun pr := ⟨2 * pr.1.1 + pr.2.1, by omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt i.1 (by decide)⟩)
  left_inv pr := by ext <;> simp <;> omega
  right_inv i := by ext; simp; omega

private lemma realJordanBlockTwo_pairFinEquiv {l : ℕ} (a b : ℝ) (q p : Fin l) (r c : Fin 2) :
    realJordanBlockTwo a b l (pairFinEquiv l (q, r)) (pairFinEquiv l (p, c)) =
      if q = p then realBlockTwo a b r c
      else if p.1 = q.1 + 1 ∧ r = c then 1 else 0 := by
  simp only [realJordanBlockTwo_apply, pairFinEquiv, Equiv.coe_fn_mk, Fin.ext_iff,
    show (2 * q.1 + r.1) / 2 = q.1 by omega, show (2 * p.1 + c.1) / 2 = p.1 by omega,
    show (2 * q.1 + r.1) % 2 = r.1 by omega, show (2 * p.1 + c.1) % 2 = c.1 by omega]

private lemma sum_realJordanBlockTwo_col {m l : ℕ} (a b : ℝ) (x y : Fin l → Fin m → ℝ)
    (p : Fin l) (c : Fin 2) :
    let w : Fin (2 * l) → Fin m → ℝ :=
      fun i ↦ if i.1 % 2 = 0 then x ⟨i.1 / 2, by omega⟩ else y ⟨i.1 / 2, by omega⟩
    (∑ q : Fin (2 * l), realJordanBlockTwo a b l q (pairFinEquiv l (p, c)) • w q) =
      (if c = 0 then a • x p - b • y p + if h : 0 < p.1 then x ⟨p.1 - 1, by omega⟩ else 0
       else b • x p + a • y p + if h : 0 < p.1 then y ⟨p.1 - 1, by omega⟩ else 0) := by
  intro w; rw [← (pairFinEquiv l).sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ q : Fin l,
      (∑ r : Fin 2, realJordanBlockTwo a b l (pairFinEquiv l (q, r)) (pairFinEquiv l (p, c)) •
        w (pairFinEquiv l (q, r))) =
        if q = p then (if c = 0 then a • x p - b • y p else b • x p + a • y p)
        else if p.1 = q.1 + 1 then (if c = 0 then x q else y q) else 0 := fun q ↦ by
    rw [Fin.sum_univ_two, realJordanBlockTwo_pairFinEquiv, realJordanBlockTwo_pairFinEquiv,
      show w (pairFinEquiv l (q, 0)) = x q by simp [w, pairFinEquiv],
      show w (pairFinEquiv l (q, 1)) = y q by
        simp [w, pairFinEquiv, show (2 * q.1 + 1) % 2 = 1 by omega,
          show (2 * q.1 + 1) / 2 = q.1 by omega]]
    by_cases hqp : q = p
    · subst hqp; fin_cases c <;> simp [sub_eq_add_neg]
    · by_cases hsucc : p.1 = q.1 + 1 <;> fin_cases c <;> simp [hqp, hsucc]
  simp_rw [hinner]
  rw [sum_fin_two_term p (fun _ ↦ if c = 0 then a • x p - b • y p else b • x p + a • y p)
    (fun q ↦ if c = 0 then x q else y q)]
  fin_cases c <;> by_cases hp : 0 < p.1 <;> simp [hp]

private lemma exists_real_block_family {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (lam : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ) (vecs : ∀ i : ι, Fin (len i) → Fin m → ℝ),
      (∀ i, 0 < len i) ∧
      (∀ i j, M *ᵥ vecs i j =
        ∑ q : Fin (len i), realJordanBlockOne lam (len i) q j • vecs i q) ∧
      (∀ i j, ofRealVec (vecs i j) ∈ (complexEnd M).maxGenEigenspace (lam : ℂ)) ∧
      LinearIndependent ℂ (fun p : Σ i : ι, Fin (len i) ↦ ofRealVec (vecs p.1 p.2)) ∧
      Submodule.span ℂ
        (Set.range fun p : Σ i : ι, Fin (len i) ↦ ofRealVec (vecs p.1 p.2)) =
        (complexEnd M).maxGenEigenspace (lam : ℂ) := by
  obtain ⟨ι, hfin, len, vecs, hpos, hact, hmem_R, hli_R, hspan_R⟩ :=
    exists_rev_jordanChain (realEnd M) lam
  have hmem_of : ∀ i j, ofRealVec (vecs i j) ∈ (complexEnd M).maxGenEigenspace (lam : ℂ) :=
    fun i j ↦ mem_maxGenEigenspace_of_intertwine ofRealVec (realEnd M) (complexEnd M) lam (lam : ℂ)
      (by ext; simp [ofRealVec]) (fun w ↦ by
        simp only [LinearMap.sub_apply, complexEnd, realEnd, Matrix.toLin'_apply,
          LinearMap.smul_apply, one_apply_eq_self]
        ext r; simp [ofRealVec, Matrix.mulVec, dotProduct]) (hmem_R i j)
  refine ⟨ι, hfin, len, vecs, hpos, fun i j ↦ by
    rw [sum_realJordanBlockOne_col]; exact hact i j, hmem_of, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro a ha p
    have hre : ∑ q : Σ i : ι, Fin (len i), (a q).re • vecs q.1 q.2 = 0 := by
      ext r; simpa [ofRealVec] using congrArg Complex.re (congrFun ha r)
    have him : ∑ q : Σ i : ι, Fin (len i), (a q).im • vecs q.1 q.2 = 0 := by
      ext r; simpa [ofRealVec] using congrArg Complex.im (congrFun ha r)
    exact Complex.ext (Fintype.linearIndependent_iff.mp hli_R _ hre p)
      (Fintype.linearIndependent_iff.mp hli_R _ him p)
  · refine le_antisymm (Submodule.span_le.mpr fun _ ⟨⟨i, j⟩, h⟩ ↦ h ▸ hmem_of i j) fun u hu ↦ ?_
    have hpart (π : (Fin m → ℂ) → Fin m → ℝ) (h0 : π 0 = 0)
        (hπ : ∀ w, π ((complexEnd M - (lam : ℂ) • 1) w) = (realEnd M - lam • 1) (π w)) :
        π u ∈ (realEnd M).maxGenEigenspace lam :=
      mem_maxGenEigenspace_of_intertwine π (complexEnd M) (realEnd M) (lam : ℂ) lam h0 hπ hu
    have hre_mem := hpart reVec (by ext; simp [reVec]) fun w ↦ by
      simp only [LinearMap.sub_apply, complexEnd, realEnd, Matrix.toLin'_apply,
        LinearMap.smul_apply, one_apply_eq_self]; ext r; simp [reVec, Matrix.mulVec, dotProduct]
    have him_mem := hpart imVec (by ext; simp [imVec]) fun w ↦ by
      simp only [LinearMap.sub_apply, complexEnd, realEnd, Matrix.toLin'_apply,
        LinearMap.smul_apply, one_apply_eq_self]; ext r; simp [imVec, Matrix.mulVec, dotProduct]
    let Sp := Submodule.span ℂ
      (Set.range fun p : Σ i : ι, Fin (len i) ↦ ofRealVec (vecs p.1 p.2))
    have hof : ∀ v ∈ (realEnd M).maxGenEigenspace lam, ofRealVec v ∈ Sp := fun v hv ↦ by
      rw [← hspan_R] at hv
      refine Submodule.span_induction (fun _ ⟨p, hp⟩ ↦ hp ▸ Submodule.subset_span ⟨p, rfl⟩)
        ((show ofRealVec (0 : Fin m → ℝ) = 0 by ext; simp [ofRealVec]).symm ▸
          Submodule.zero_mem Sp)
        (fun x y _ _ hx hy ↦ (show ofRealVec (x + y) = ofRealVec x + ofRealVec y by
          ext r; simp [ofRealVec]).symm ▸ Submodule.add_mem Sp hx hy)
        (fun a x _ hx ↦ (show ofRealVec (a • x) = (a : ℂ) • ofRealVec x by
          ext r; simp [ofRealVec]).symm ▸ Submodule.smul_mem Sp _ hx) hv
    exact (show u = ofRealVec (reVec u) + Complex.I • ofRealVec (imVec u) by
      ext r; simp [ofRealVec, reVec, imVec, mul_comm Complex.I, Complex.re_add_im]) ▸
      Submodule.add_mem Sp (hof _ hre_mem) (Submodule.smul_mem Sp _ (hof _ him_mem))

private lemma exists_complex_block_family {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {μ : ℂ}
    (hμ : 0 < μ.im) :
    ∃ (ι : Type) (_ : Fintype ι) (len : ι → ℕ)
      (vecs : ∀ i : ι, Fin (2 * len i) → Fin m → ℝ),
      (∀ i, 0 < len i) ∧
      (∀ i j, M *ᵥ vecs i j =
        ∑ q : Fin (2 * len i), realJordanBlockTwo μ.re μ.im (len i) q j • vecs i q) ∧
      (∀ i j, ofRealVec (vecs i j) ∈
        (complexEnd M).maxGenEigenspace μ ⊔ (complexEnd M).maxGenEigenspace (star μ)) ∧
      LinearIndependent ℂ (fun p : Σ i : ι, Fin (2 * len i) ↦ ofRealVec (vecs p.1 p.2)) ∧
      Submodule.span ℂ
        (Set.range fun p : Σ i : ι, Fin (2 * len i) ↦ ofRealVec (vecs p.1 p.2)) =
        (complexEnd M).maxGenEigenspace μ ⊔ (complexEnd M).maxGenEigenspace (star μ) := by
  let T := complexEnd M
  obtain ⟨ι, hfin, len, u, hpos, hTu, hu_mem, hu_li, hu_span⟩ := exists_rev_jordanChain T μ
  let vecs : ∀ i : ι, Fin (2 * len i) → Fin m → ℝ :=
    fun i j ↦ if j.1 % 2 = 0 then reVec (u i ⟨j.1 / 2, by omega⟩)
      else imVec (u i ⟨j.1 / 2, by omega⟩)
  have hconj_li : LinearIndependent ℂ (fun p : Σ i : ι, Fin (len i) ↦ conjVec (u p.1 p.2)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha p
    have hc : ∑ q : Σ i : ι, Fin (len i), star (a q) • u q.1 q.2 = 0 := by
      ext r; simpa [conjVec] using congrArg star (congrFun ha r)
    simpa using congrArg star (Fintype.linearIndependent_iff.mp hu_li _ hc p)
  have hdisj : Disjoint (T.maxGenEigenspace μ) (T.maxGenEigenspace (star μ)) :=
    T.disjoint_genEigenspace (fun h ↦ by
      have := congrArg Complex.im h; simp only [Complex.star_def, Complex.conj_im] at this
      linarith) ⊤ ⊤
  have hmem_of : ∀ i j, ofRealVec (vecs i j) ∈
      T.maxGenEigenspace μ ⊔ T.maxGenEigenspace (star μ) := fun i j ↦ by
    dsimp [vecs]; have h1 := hu_mem i ⟨j.1 / 2, by omega⟩
    have h2 := conjVec_mem_maxGenEigenspace M μ h1
    split_ifs
    · rw [ofRealVec_reVec_eq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2))
    · rw [ofRealVec_imVec_eq]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2))
  have hw0 (i : ι) (p : Fin (len i)) :
      vecs i (pairFinEquiv (len i) (p, 0)) = reVec (u i p) := by simp [vecs, pairFinEquiv]
  have hw1 (i : ι) (p : Fin (len i)) :
      vecs i (pairFinEquiv (len i) (p, 1)) = imVec (u i p) := by
    simp [vecs, pairFinEquiv, show (2 * p.1 + 1) % 2 = 1 by omega,
      show (2 * p.1 + 1) / 2 = p.1 by omega]
  refine ⟨ι, hfin, len, vecs, hpos, ?_, hmem_of, ?_, ?_⟩
  · intro i j
    obtain ⟨⟨p, c2⟩, rfl⟩ : ∃ pr, pairFinEquiv (len i) pr = j :=
      ⟨(pairFinEquiv (len i)).symm j, (pairFinEquiv (len i)).apply_symm_apply j⟩
    rw [sum_realJordanBlockTwo_col μ.re μ.im (fun p ↦ reVec (u i p)) (fun p ↦ imVec (u i p))]
    have hact : M.map Complex.ofRealHom *ᵥ u i p =
        μ • u i p + if h : 0 < p.1 then u i ⟨p.1 - 1, by omega⟩ else 0 := hTu i p
    match c2 with
    | 0 =>
      rw [hw0, show M *ᵥ reVec (u i p) = reVec (M.map Complex.ofRealHom *ᵥ u i p) by
        ext r; simp [reVec, Matrix.mulVec, dotProduct], hact]
      ext r; by_cases hp : 0 < p.1 <;> simp [hp, reVec, imVec, Complex.mul_re]
    | 1 =>
      rw [hw1, show M *ᵥ imVec (u i p) = imVec (M.map Complex.ofRealHom *ᵥ u i p) by
        ext r; simp [imVec, Matrix.mulVec, dotProduct], hact]
      ext r; by_cases hp : 0 < p.1 <;> simp [hp, reVec, imVec, Complex.mul_im] <;> ring
  · rw [Fintype.linearIndependent_iff]; intro coeff hcoeff
    let ePair : (Σ i : ι, Fin (len i) × Fin 2) ≃ Σ i : ι, Fin (2 * len i) :=
      Equiv.sigmaCongrRight fun i ↦ pairFinEquiv (len i)
    let a : (Σ i : ι, Fin (len i)) → ℂ := fun q ↦ coeff ⟨q.1, pairFinEquiv (len q.1) (q.2, 0)⟩
    let b : (Σ i : ι, Fin (len i)) → ℂ := fun q ↦ coeff ⟨q.1, pairFinEquiv (len q.1) (q.2, 1)⟩
    have hsplit : ∀ i : ι,
        (∑ pr : Fin (len i) × Fin 2,
          coeff ⟨i, pairFinEquiv (len i) pr⟩ • ofRealVec (vecs i (pairFinEquiv (len i) pr))) =
          ∑ p : Fin (len i),
            (((2 : ℂ)⁻¹ * a ⟨i, p⟩ - (Complex.I / 2) * b ⟨i, p⟩) • u i p +
              ((2 : ℂ)⁻¹ * a ⟨i, p⟩ + (Complex.I / 2) * b ⟨i, p⟩) • conjVec (u i p)) := fun i ↦ by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.sum_univ_two, hw0, hw1, ofRealVec_reVec_eq, ofRealVec_imVec_eq]
      change a ⟨i, p⟩ • (2 : ℂ)⁻¹ • (u i p + conjVec (u i p)) +
        b ⟨i, p⟩ • (-(Complex.I / 2)) • (u i p - conjVec (u i p)) = _
      ext r; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    set S₁ := ∑ q : Σ i : ι, Fin (len i), ((2 : ℂ)⁻¹ * a q - (Complex.I / 2) * b q) • u q.1 q.2
    set S₂ := ∑ q : Σ i : ι, Fin (len i),
      ((2 : ℂ)⁻¹ * a q + (Complex.I / 2) * b q) • conjVec (u q.1 q.2)
    have hsum_eq : S₁ + S₂ = 0 := by
      rw [← hcoeff, ← ePair.sum_comp, Fintype.sum_sigma]
      dsimp only [S₁, S₂]; rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_add_distrib, ← hsplit i]; rfl
    have hS₁_eq : S₁ = 0 := by
      have hmem : S₁ ∈ T.maxGenEigenspace μ ⊓ T.maxGenEigenspace (star μ) :=
        ⟨Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hu_mem q.1 q.2),
          (eq_neg_of_add_eq_zero_left hsum_eq) ▸ Submodule.neg_mem _ (Submodule.sum_mem _ fun q _ ↦
            Submodule.smul_mem _ _ (conjVec_mem_maxGenEigenspace M μ (hu_mem q.1 q.2)))⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at hmem
    have h1 := Fintype.linearIndependent_iff.mp hu_li _ hS₁_eq
    have h2 := Fintype.linearIndependent_iff.mp hconj_li _ (by simpa [hS₁_eq] using hsum_eq)
    intro ⟨i, j⟩
    obtain ⟨⟨p, c2⟩, rfl⟩ : ∃ pr, pairFinEquiv (len i) pr = j :=
      ⟨(pairFinEquiv (len i)).symm j, (pairFinEquiv (len i)).apply_symm_apply j⟩
    match c2 with
    | 0 => have hsum := congrArg₂ (· + ·) (h1 ⟨i, p⟩) (h2 ⟨i, p⟩); ring_nf at hsum; exact hsum
    | 1 =>
      have hdiff := congrArg₂ (· - ·) (h2 ⟨i, p⟩) (h1 ⟨i, p⟩)
      have hIb : Complex.I * b ⟨i, p⟩ = 0 := by linear_combination hdiff
      exact (mul_eq_zero.mp hIb).resolve_left Complex.I_ne_zero
  · refine le_antisymm (Submodule.span_le.mpr fun _ ⟨⟨i, j⟩, h⟩ ↦ h ▸ hmem_of i j) ?_
    let Sp := Submodule.span ℂ
      (Set.range fun q : Σ i : ι, Fin (2 * len i) ↦ ofRealVec (vecs q.1 q.2))
    have hu_in : ∀ i p, u i p ∈ Sp ∧ conjVec (u i p) ∈ Sp := fun i p ↦ by
      have hre : ofRealVec (reVec (u i p)) ∈ Sp := hw0 i p ▸ Submodule.subset_span ⟨⟨i, _⟩, rfl⟩
      have him : ofRealVec (imVec (u i p)) ∈ Sp := hw1 i p ▸ Submodule.subset_span ⟨⟨i, _⟩, rfl⟩
      exact ⟨(show u i p = ofRealVec (reVec (u i p)) + Complex.I • ofRealVec (imVec (u i p)) by
          ext r; simp [ofRealVec, reVec, imVec, mul_comm Complex.I, Complex.re_add_im]).symm ▸
          Submodule.add_mem Sp hre (Submodule.smul_mem Sp _ him),
        (show conjVec (u i p) = ofRealVec (reVec (u i p)) - Complex.I • ofRealVec (imVec (u i p))
          by ext r; apply Complex.ext <;> simp [ofRealVec, reVec, imVec, conjVec]).symm ▸
          Submodule.sub_mem Sp hre (Submodule.smul_mem Sp _ him)⟩
    refine sup_le
      (by rw [← hu_span, Submodule.span_le]; rintro _ ⟨⟨i, p⟩, rfl⟩; exact (hu_in i p).1)
      fun w hw ↦ ?_
    have hcw : conjVec w ∈ Submodule.span ℂ (Set.range fun q : Σ i : ι, Fin (len i) ↦ u q.1 q.2) :=
      hu_span.symm ▸ (by simpa [T] using conjVec_mem_maxGenEigenspace M (star μ) hw)
    have hconj_mem : ∀ z ∈ Submodule.span ℂ
        (Set.range fun q : Σ i : ι, Fin (len i) ↦ u q.1 q.2), conjVec z ∈ Sp := fun z hz ↦
      Submodule.span_induction (fun _ ⟨⟨i, p⟩, h⟩ ↦ h ▸ (hu_in i p).2)
        ((show conjVec (0 : Fin m → ℂ) = 0 by ext r; simp [conjVec]).symm ▸ Submodule.zero_mem Sp)
        (fun x y _ _ hx hy ↦ (show conjVec (x + y) = conjVec x + conjVec y by
          ext r; simp [conjVec]).symm ▸ Submodule.add_mem Sp hx hy)
        (fun c x _ hx ↦ (show conjVec (c • x) = star c • conjVec x by
          ext r; simp [conjVec]).symm ▸ Submodule.smul_mem Sp _ hx) hz
    exact (show conjVec (conjVec w) = w by ext r; simp [conjVec]) ▸ hconj_mem (conjVec w) hcw

private def repSubspace {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (γ : {μ : ℂ // μ.im = 0} ⊕ {μ : ℂ // 0 < μ.im}) : Submodule ℂ (Fin m → ℂ) :=
  match γ with
  | .inl μ => (complexEnd M).maxGenEigenspace μ.1
  | .inr μ => (complexEnd M).maxGenEigenspace μ.1 ⊔ (complexEnd M).maxGenEigenspace (star μ.1)

private lemma exists_rep_block_family {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (γ : {μ : ℂ // μ.im = 0} ⊕ {μ : ℂ // 0 < μ.im}) :
    ∃ (ι : Type) (_ : Fintype ι) (spec : ι → RealJordanBlockSpec)
      (vecs : ∀ i : ι, Fin (spec i).dim → Fin m → ℝ),
      (∀ i, (spec i).IsWellFormed) ∧
      (∀ i j, M *ᵥ vecs i j = ∑ q : Fin (spec i).dim, (spec i).matrix q j • vecs i q) ∧
      (∀ i j, ofRealVec (vecs i j) ∈ repSubspace M γ) ∧
      LinearIndependent ℂ (fun p : Σ i : ι, Fin (spec i).dim ↦ ofRealVec (vecs p.1 p.2)) ∧
      Submodule.span ℂ
        (Set.range fun p : Σ i : ι, Fin (spec i).dim ↦ ofRealVec (vecs p.1 p.2)) =
        repSubspace M γ := by
  rcases γ with ⟨μ, hμ⟩ | ⟨μ, hμ⟩
  · have hμ_eq : (μ.re : ℂ) = μ := Complex.ext rfl (by simp [hμ])
    obtain ⟨ι, hfin, len, vecs, hpos, hact, hmem, hli, hspan⟩ := exists_real_block_family M μ.re
    exact ⟨ι, hfin, fun i ↦ RealJordanBlockSpec.real μ.re (len i), vecs,
      fun i ↦ (RealJordanBlockSpec.isWellFormed_real_iff _ _).mpr (hpos i),
      fun i j ↦ by rw [RealJordanBlockSpec.matrix_real]; exact hact i j,
      by simpa [repSubspace, hμ_eq] using hmem, hli, by simpa [repSubspace, hμ_eq] using hspan⟩
  · obtain ⟨ι, hfin, len, vecs, hpos, hact, hmem, hli, hspan⟩ := exists_complex_block_family M hμ
    exact ⟨ι, hfin, fun i ↦ RealJordanBlockSpec.complex μ.re μ.im (len i), vecs,
      fun i ↦ (RealJordanBlockSpec.isWellFormed_complex_iff _ _ _).mpr ⟨hpos i, hμ.ne'⟩,
      fun i j ↦ by rw [RealJordanBlockSpec.matrix_complex]; exact hact i j,
      hmem, hli, hspan⟩

/-- Every real `m × m` matrix `M` is conjugate over `ℝ` to a block-diagonal real Jordan matrix
`Matrix.realBlockDiag blocks` built from well-formed `RealJordanBlockSpec` blocks whose dimensions
sum to `m`. -/
theorem exists_realJordanForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ∃ (s : ℕ) (blocks : Fin s → RealJordanBlockSpec)
      (hdim : ∑ k : Fin s, (blocks k).dim = m)
      (P : Matrix (Fin m) (Fin m) ℝ),
      (∀ k, (blocks k).IsWellFormed) ∧
        P.det ≠ 0 ∧
        P * M * P⁻¹ = Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) := by
  classical
  let T := complexEnd M
  let eigs : Finset ℂ := T.finite_hasEigenvalue.toFinset
  have heigs : ∀ μ : ℂ, μ ∈ eigs ↔ T.maxGenEigenspace μ ≠ ⊥ := fun μ ↦ by
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun h heq ↦ h (eq_bot_iff.mpr (heq ▸ Module.End.eigenspace_le_maxGenEigenspace)),
      fun h ↦ ?_⟩
    obtain ⟨v, _, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have : Nontrivial (Fin m → ℂ) := ⟨⟨v, 0, hv0⟩⟩
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at h
    exact (Module.End.hasGenEigenvalue_iff_hasEigenvalue Module.finrank_pos).mp h
  let realEigs : Finset ℂ := eigs.filter fun μ ↦ μ.im = 0
  let uhpEigs : Finset ℂ := eigs.filter fun μ ↦ 0 < μ.im
  let Rep := {μ : ℂ // μ ∈ realEigs} ⊕ {μ : ℂ // μ ∈ uhpEigs}
  let toRep : Rep → {μ : ℂ // μ.im = 0} ⊕ {μ : ℂ // 0 < μ.im}
    | .inl μ => .inl ⟨μ.1, (Finset.mem_filter.mp μ.2).2⟩
    | .inr μ => .inr ⟨μ.1, (Finset.mem_filter.mp μ.2).2⟩
  let W : Rep → Submodule ℂ (Fin m → ℂ) := fun γ ↦ repSubspace M (toRep γ)
  let eSet : Rep → Set ℂ
    | .inl μ => {μ.1}
    | .inr μ => {μ.1, star μ.1}
  have hW_eq : ∀ γ : Rep, W γ = ⨆ ν ∈ eSet γ, T.maxGenEigenspace ν := by
    rintro (⟨μ, _⟩ | ⟨μ, _⟩) <;> simp [W, repSubspace, toRep, eSet, T, iSup_or, iSup_sup_eq]
  have heSet_disj : ∀ {γ₁ γ₂ : Rep}, γ₁ ≠ γ₂ → Disjoint (eSet γ₁) (eSet γ₂) := by
    intro γ₁ γ₂ hne; rw [Set.disjoint_left]; intro ν h₁ h₂
    have hcim : ∀ z : ℂ, (star z).im = -z.im := fun _ ↦ Complex.conj_im _
    have hmix : ∀ {a b : ℂ}, a ∈ realEigs → b ∈ uhpEigs → ν = a → ν = b ∨ ν = star b → False :=
      fun ha hb h1 h2 ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
        rcases h2 with h | h <;>
          (have := congrArg Complex.im (h1.symm.trans h); try rw [hcim] at this
           linarith)
    rcases γ₁ with ⟨μ₁, hμ₁⟩ | ⟨μ₁, hμ₁⟩ <;> rcases γ₂ with ⟨μ₂, hμ₂⟩ | ⟨μ₂, hμ₂⟩ <;>
      simp only [eSet, Set.mem_singleton_iff, Set.mem_insert_iff] at h₁ h₂
    · exact hne (congrArg Sum.inl (Subtype.ext (h₁.symm.trans h₂)))
    · exact hmix hμ₁ hμ₂ h₁ h₂
    · exact hmix hμ₂ hμ₁ h₂ h₁
    · have him₁ := (Finset.mem_filter.mp hμ₁).2; have him₂ := (Finset.mem_filter.mp hμ₂).2
      rcases h₁ with rfl | rfl <;> rcases h₂ with h | h
      · exact hne (congrArg Sum.inr (Subtype.ext h))
      · have := congrArg Complex.im h; rw [hcim] at this; linarith
      · have := congrArg Complex.im h; rw [hcim] at this; linarith
      · exact hne (congrArg Sum.inr (Subtype.ext (star_injective h)))
  have hW_indep : iSupIndep W := by
    rw [iSupIndep_def]; intro γ; rw [hW_eq γ]
    refine (T.independent_maxGenEigenspace.disjoint_biSup_biSup (by
      rw [Set.disjoint_iUnion₂_right]; exact fun γ' hne ↦ heSet_disj hne.symm)).mono_right
      (iSup₂_le fun γ' hne ↦ (hW_eq γ').le.trans (iSup₂_le fun ν hν ↦
        le_biSup (f := T.maxGenEigenspace) (Set.mem_iUnion₂.mpr ⟨γ', hne, hν⟩)))
  have hW_top : ⨆ γ : Rep, W γ = ⊤ := by
    rw [← top_le_iff, ← Module.End.iSup_maxGenEigenspace_eq_top T]
    refine iSup_le fun μ ↦ ?_
    by_cases hbot : T.maxGenEigenspace μ = ⊥
    · rw [hbot]; exact bot_le
    · have hmem : μ ∈ eigs := (heigs μ).mpr hbot
      rcases lt_trichotomy μ.im 0 with hlt | heq | hgt
      · have hstar_bot : T.maxGenEigenspace (star μ) ≠ ⊥ := fun hsb ↦ by
          obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
          have hcv := conjVec_mem_maxGenEigenspace M μ hv
          rw [hsb, Submodule.mem_bot] at hcv
          exact hv0 (by ext r; simpa [conjVec] using congrArg star (congrFun hcv r))
        have hstar_uhp : star μ ∈ uhpEigs := Finset.mem_filter.mpr
          ⟨(heigs (star μ)).mpr hstar_bot,
            by simp only [Complex.star_def, Complex.conj_im]; linarith⟩
        refine le_trans ?_ (le_iSup W (Sum.inr ⟨star μ, hstar_uhp⟩))
        change T.maxGenEigenspace μ ≤
          T.maxGenEigenspace (star μ) ⊔ T.maxGenEigenspace (star (star μ))
        rw [star_star]; exact le_sup_right
      · exact le_iSup W (Sum.inl ⟨μ, Finset.mem_filter.mpr ⟨hmem, heq⟩⟩)
      · exact le_trans le_sup_left (le_iSup W (Sum.inr ⟨μ, Finset.mem_filter.mpr ⟨hmem, hgt⟩⟩))
  choose ι hfin spec vecs hwf hact hmem hli hspan using
    fun γ : Rep ↦ exists_rep_block_family M (toRep γ)
  let _ : ∀ γ : Rep, Fintype (ι γ) := hfin
  let BlkIdx := Σ γ : Rep, ι γ
  let s : ℕ := Fintype.card BlkIdx
  let eBlk : Fin s ≃ BlkIdx := (Fintype.equivFin BlkIdx).symm
  let blocks : Fin s → RealJordanBlockSpec := fun k ↦ spec (eBlk k).1 (eBlk k).2
  let bVec : ∀ k : Fin s, Fin (blocks k).dim → Fin m → ℝ :=
    fun k j ↦ vecs (eBlk k).1 (eBlk k).2 j
  let fVec : (Σ k : Fin s, Fin (blocks k).dim) → Fin m → ℝ := fun p ↦ bVec p.1 p.2
  let eTotal : (Σ k : Fin s, Fin (blocks k).dim) ≃
      Σ γ : Rep, Σ i : ι γ, Fin (spec γ i).dim :=
    (Equiv.sigmaCongrLeft (β := fun ab : BlkIdx ↦ Fin (spec ab.1 ab.2).dim) eBlk).trans
      (Equiv.sigmaAssoc (fun γ i ↦ Fin (spec γ i).dim))
  have hli_total_C : LinearIndependent ℂ (fun p ↦ ofRealVec (fVec p)) := by
    suffices h : LinearIndependent ℂ
        (fun p : Σ γ : Rep, Σ i : ι γ, Fin (spec γ i).dim ↦ ofRealVec (vecs p.1 p.2.1 p.2.2)) by
      exact h.comp eTotal eTotal.injective
    rw [Fintype.linearIndependent_iff]; intro a ha
    rw [Fintype.sum_sigma] at ha; dsimp only at ha
    have hterm : ∀ γ : Rep,
        (∑ q : Σ i : ι γ, Fin (spec γ i).dim, a ⟨γ, q⟩ • ofRealVec (vecs γ q.1 q.2)) = 0 := by
      intro γ
      set vγ := ∑ q : Σ i : ι γ, Fin (spec γ i).dim, a ⟨γ, q⟩ • ofRealVec (vecs γ q.1 q.2)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ)] at ha
      have hvγ : vγ = -∑ γ' ∈ Finset.univ.erase γ,
          ∑ q : Σ i : ι γ', Fin (spec γ' i).dim, a ⟨γ', q⟩ • ofRealVec (vecs γ' q.1 q.2) :=
        eq_neg_of_add_eq_zero_left ha
      have hbot : vγ ∈ W γ ⊓ ⨆ (γ' : Rep) (_ : γ' ≠ γ), W γ' :=
        ⟨Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hmem γ q.1 q.2),
          hvγ.symm ▸ Submodule.neg_mem _ (Submodule.sum_mem _ fun γ' hγ' ↦
            Submodule.mem_iSup_of_mem γ' (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hγ').1
              (Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hmem γ' q.1 q.2))))⟩
      rwa [(iSupIndep_def.mp hW_indep γ).eq_bot, Submodule.mem_bot] at hbot
    rintro ⟨γ, q⟩
    exact Fintype.linearIndependent_iff.mp (hli γ) (fun q' ↦ a ⟨γ, q'⟩) (hterm γ) q
  have hspan_total_C : Submodule.span ℂ (Set.range fun p ↦ ofRealVec (fVec p)) = ⊤ := by
    have hrange : Set.range (fun p ↦ ofRealVec (fVec p)) =
        Set.range (fun q : Σ γ : Rep, Σ i : ι γ, Fin (spec γ i).dim ↦
          ofRealVec (vecs q.1 q.2.1 q.2.2)) :=
      EquivLike.range_comp (fun q : Σ γ : Rep, Σ i : ι γ, Fin (spec γ i).dim ↦
        ofRealVec (vecs q.1 q.2.1 q.2.2)) eTotal
    rw [hrange, eq_top_iff, ← hW_top]
    refine iSup_le fun γ ↦ ?_; dsimp only [W]; rw [← hspan γ, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩; exact Submodule.subset_span ⟨⟨γ, ⟨i, j⟩⟩, rfl⟩
  have hdim : ∑ k : Fin s, (blocks k).dim = m := by
    have hcard := Module.finrank_eq_card_basis (Module.Basis.mk hli_total_C hspan_total_C.ge)
    simp only [Module.finrank_fin_fun, Fintype.card_sigma, Fintype.card_fin] at hcard
    exact hcard.symm
  have hli_total_R : LinearIndependent ℝ fVec := by
    rw [Fintype.linearIndependent_iff]; intro a ha p
    have hC : ∑ q, (a q : ℂ) • ofRealVec (fVec q) = 0 := by
      ext r; simpa [ofRealVec] using congrArg Complex.ofReal (congrFun ha r)
    exact Complex.ofReal_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_total_C _ hC p)
  let eIdx : (Σ k : Fin s, Fin (blocks k).dim) ≃ Fin m := finSigmaFinEquiv.trans (finCongr hdim)
  have hli_fin := hli_total_R.comp eIdx.symm eIdx.symm.injective
  let bR : Module.Basis (Fin m) ℝ (Fin m → ℝ) := Module.Basis.mk hli_fin
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli_fin, Fintype.card_fin, Module.finrank_fin_fun])).ge
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := (Pi.basisFun ℝ (Fin m)).equiv bR (Equiv.refl _)
  let Q : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.toLinearMap
  let P : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    dsimp [P, Q]; rw [← LinearMap.toMatrix'_comp,
      show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id by ext x; simp,
      LinearMap.toMatrix'_id]
  have hQ_apply : ∀ r c, Q r c = fVec (eIdx.symm c) r := fun r c ↦ by
    rw [show Q r c = (e (Pi.single c 1)) r from LinearMap.toMatrix'_apply _ r c,
      ← Pi.basisFun_apply ℝ (Fin m) c, Module.Basis.equiv_apply]; simp [bR]
  have hMQ : M * Q = Q * Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) := by
    ext r c
    obtain ⟨⟨k, j⟩, rfl⟩ : ∃ p, eIdx p = c := ⟨eIdx.symm c, eIdx.apply_symm_apply c⟩
    have hLHS : (M * Q) r (eIdx ⟨k, j⟩) =
        ∑ q : Fin (blocks k).dim, (blocks k).matrix q j * bVec k q r := by
      rw [Matrix.mul_apply, show ∑ x : Fin m, M r x * Q x (eIdx ⟨k, j⟩) = (M *ᵥ bVec k j) r by
        simp [Matrix.mulVec, dotProduct, hQ_apply, fVec], hact (eBlk k).1 (eBlk k).2 j]
      simp [bVec, blocks]
    have hRHS : (Q * Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks))
        r (eIdx ⟨k, j⟩) = ∑ q : Fin (blocks k).dim, bVec k q r * (blocks k).matrix q j := by
      rw [Matrix.mul_apply, ← eIdx.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k]
      · exact Finset.sum_congr rfl fun q _ ↦ by
          rw [hQ_apply, Equiv.symm_apply_apply]
          simp [eIdx, fVec, Matrix.reindex_apply, realBlockDiag_apply_equiv_self]
      · intro k' _ hk'; exact Finset.sum_eq_zero fun q _ ↦ by
          simp [eIdx, Matrix.reindex_apply, realBlockDiag_apply_equiv_ne blocks hk']
      · exact fun h ↦ absurd (Finset.mem_univ k) h
    rw [hLHS, hRHS]; exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  refine ⟨s, blocks, hdim, P, fun k ↦ hwf (eBlk k).1 (eBlk k).2,
    Matrix.det_ne_zero_of_right_inverse hPQ, ?_⟩
  rw [Matrix.inv_eq_right_inv hPQ, Matrix.mul_assoc, hMQ, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]

/-- `GL (Fin m) ℝ` form of real Jordan normal form existence. -/
theorem exists_realJordanForm_gl {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ∃ (s : ℕ) (blocks : Fin s → RealJordanBlockSpec)
      (hdim : ∑ k : Fin s, (blocks k).dim = m) (P : GL (Fin m) ℝ),
      (∀ k, (blocks k).IsWellFormed) ∧
        P.val * M * (P⁻¹ : GL (Fin m) ℝ).val =
          Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) := by
  obtain ⟨s, blocks, hdim, P, hwf, hdet, hconj⟩ := exists_realJordanForm M
  let Pgl : GL (Fin m) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero P hdet
  have hinv : (Pgl⁻¹ : GL (Fin m) ℝ).val = P⁻¹ :=
    (Matrix.inv_eq_right_inv (show P * (Pgl⁻¹ : GL (Fin m) ℝ).val = 1 by
      exact_mod_cast Units.mul_inv Pgl)).symm
  exact ⟨s, blocks, hdim, Pgl, hwf, by rw [hinv]; exact hconj⟩

/-- Every well-formed block in an invertible `Matrix.realBlockDiag blocks` has positive modulus. -/
theorem realBlockDiag_modulus_pos_of_det_ne_zero {s : ℕ} {blocks : Fin s → RealJordanBlockSpec}
    (hwf : ∀ k, (blocks k).IsWellFormed) (hdet : (realBlockDiag blocks).det ≠ 0) (k : Fin s) :
    0 < (blocks k).modulus := by
  have hunit : IsUnit (realBlockDiag blocks) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  exact ((isUnit_realJordanBlockSpec_matrix_iff (blocks k)).mp
    ((isUnit_realBlockDiag_iff blocks).mp hunit k)).resolve_left (hwf k).dim_pos.ne'

/-- If `s > 0`, every block is well-formed, and `|(realBlockDiag blocks).det| ≥ 1`, then at least
one block has spectral modulus `≥ 1`. -/
theorem exists_modulus_ge_one_of_one_le_abs_det {s : ℕ} {blocks : Fin s → RealJordanBlockSpec}
    (hwf : ∀ k, (blocks k).IsWellFormed) (hs : 0 < s) (hdet : 1 ≤ |(realBlockDiag blocks).det|) :
    ∃ k : Fin s, 1 ≤ (blocks k).modulus := by
  by_contra h; push Not at h
  have hlt : |(realBlockDiag blocks).det| < 1 := by
    let k₀ : Fin s := ⟨0, hs⟩
    rw [abs_det_realBlockDiag, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hk₀_lt := pow_lt_one₀ (blocks k₀).modulus_nonneg (h k₀) (hwf k₀).dim_pos.ne'
    have hrest_nn : 0 ≤ ∏ k ∈ Finset.univ.erase k₀, (blocks k).modulus ^ (blocks k).dim :=
      Finset.prod_nonneg fun k _ ↦ pow_nonneg (blocks k).modulus_nonneg _
    have hrest_le : ∏ k ∈ Finset.univ.erase k₀, (blocks k).modulus ^ (blocks k).dim ≤ 1 := by
      have hprod_le : ∀ t : Finset (Fin s), ∏ k ∈ t, (blocks k).modulus ^ (blocks k).dim ≤ 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert k t hkt ih =>
          rw [Finset.prod_insert hkt]
          have h1 : (blocks k).modulus ^ (blocks k).dim ≤ 1 :=
            (pow_lt_one₀ (blocks k).modulus_nonneg (h k) (hwf k).dim_pos.ne').le
          have h2 : 0 ≤ ∏ j ∈ t, (blocks j).modulus ^ (blocks j).dim :=
            Finset.prod_nonneg fun j _ ↦ pow_nonneg (blocks j).modulus_nonneg _
          nlinarith [h1, h2, pow_nonneg (blocks k).modulus_nonneg (blocks k).dim]
      exact hprod_le (Finset.univ.erase k₀)
    nlinarith [hk₀_lt, hrest_nn, hrest_le, pow_nonneg (blocks k₀).modulus_nonneg (blocks k₀).dim]
  linarith

end RealJordanExistence

/-! ### 2. Invariant spectral block projections (`V_e`, `V_u`, `V_c`) -/

section SpectralProjections

variable {s : ℕ} (blocks : Fin s → RealJordanBlockSpec)

/-- Block-filtering linear projection retaining coordinates in blocks satisfying `p`. -/
@[expose] noncomputable def realBlockFilterProj (p : RealJordanBlockSpec → Prop) :
    (Fin (∑ k, (blocks k).dim) → ℝ) →ₗ[ℝ] (Fin (∑ k, (blocks k).dim) → ℝ) where
  toFun x i :=
    @ite _ (p (blocks (finSigmaFinEquiv.symm i).1)) (Classical.propDecidable _) (x i) 0
  map_add' x y := by ext i; dsimp; split_ifs <;> simp
  map_smul' c x := by ext i; dsimp; split_ifs <;> simp

theorem realBlockFilterProj_def (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    realBlockFilterProj blocks p x = fun i ↦
      @ite _ (p (blocks (finSigmaFinEquiv.symm i).1)) (Classical.propDecidable _) (x i) 0 := rfl

@[simp] theorem realBlockFilterProj_apply (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (i : Fin (∑ k, (blocks k).dim)) :
    realBlockFilterProj blocks p x i =
      @ite _ (p (blocks (finSigmaFinEquiv.symm i).1)) (Classical.propDecidable _) (x i) 0 := rfl

private lemma ext_realBlockSlice {blocks : Fin s → RealJordanBlockSpec}
    {x y : Fin (∑ k, (blocks k).dim) → ℝ}
    (h : ∀ k : Fin s, realBlockSlice blocks x k = realBlockSlice blocks y k) : x = y := by
  ext i; simpa [realBlockSlice_apply] using
    congrFun (h (finSigmaFinEquiv.symm i).1) (finSigmaFinEquiv.symm i).2

private lemma realBlockSlice_zero (k : Fin s) : realBlockSlice blocks 0 k = 0 := by
  ext i; simp [realBlockSlice_apply]

private lemma realBlockSlice_add (x y : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    realBlockSlice blocks (x + y) k = realBlockSlice blocks x k + realBlockSlice blocks y k := by
  ext i; simp [realBlockSlice_apply]

/-- Block-slice action of `Matrix.realBlockFilterProj`. -/
@[simp] theorem realBlockSlice_realBlockFilterProj (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) (k : Fin s) :
    realBlockSlice blocks (realBlockFilterProj blocks p x) k =
      @ite _ (p (blocks k)) (Classical.propDecidable _) (realBlockSlice blocks x k) 0 := by
  ext j
  simp only [realBlockSlice_apply, realBlockFilterProj_apply]
  by_cases hp : p (blocks k) <;> simp [hp]

/-- Idempotence of `Matrix.realBlockFilterProj`. -/
@[simp] theorem realBlockFilterProj_idem (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    realBlockFilterProj blocks p (realBlockFilterProj blocks p x) =
      realBlockFilterProj blocks p x :=
  ext_realBlockSlice fun k ↦ by
    classical
    simp only [realBlockSlice_realBlockFilterProj]; split_ifs <;> rfl

/-- Composition of `Matrix.realBlockFilterProj` for disjoint predicates vanishes. -/
theorem realBlockFilterProj_comp_eq_zero {p q : RealJordanBlockSpec → Prop}
    (hdisj : ∀ b, ¬ (p b ∧ q b)) (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    realBlockFilterProj blocks p (realBlockFilterProj blocks q x) = 0 :=
  ext_realBlockSlice fun k ↦ by
    classical
    simp only [realBlockSlice_realBlockFilterProj, realBlockSlice_zero]
    split_ifs with hp hq
    · exact absurd ⟨hp, hq⟩ (hdisj (blocks k))
    all_goals rfl

/-- `Matrix.realBlockDiag` commutes with every `Matrix.realBlockFilterProj`. -/
theorem realBlockDiag_mulVec_realBlockFilterProj (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    realBlockDiag blocks *ᵥ realBlockFilterProj blocks p x =
      realBlockFilterProj blocks p (realBlockDiag blocks *ᵥ x) :=
  ext_realBlockSlice fun k ↦ by
    classical
    simp only [realBlockDiag_mulVec, realBlockSlice_realBlockFilterProj]; split_ifs <;> simp

/-- `(Matrix.realBlockDiag blocks)⁻¹` commutes with every `Matrix.realBlockFilterProj`. -/
theorem realBlockDiag_inv_mulVec_realBlockFilterProj (hunit : ∀ k, IsUnit (blocks k).matrix)
    (p : RealJordanBlockSpec → Prop) (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    (realBlockDiag blocks)⁻¹ *ᵥ realBlockFilterProj blocks p x =
      realBlockFilterProj blocks p ((realBlockDiag blocks)⁻¹ *ᵥ x) :=
  ext_realBlockSlice fun k ↦ by
    classical
    simp only [realBlockDiag_inv_mulVec blocks hunit, realBlockSlice_realBlockFilterProj]
    split_ifs <;> simp

/-- Every `Matrix.realBlockFilterProj` is non-expansive in the supremum norm. -/
theorem norm_realBlockFilterProj_le (p : RealJordanBlockSpec → Prop)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) : ‖realBlockFilterProj blocks p x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ by
    classical
    rw [realBlockFilterProj_apply]; split_ifs
    · exact norm_le_pi_norm x i
    · simp [norm_nonneg]

/-- Each active block slice has norm bounded by the projected vector norm. -/
theorem norm_realBlockSlice_le_realBlockFilterProj {p : RealJordanBlockSpec → Prop} {k : Fin s}
    (hp : p (blocks k)) (x : Fin (∑ j, (blocks j).dim) → ℝ) :
    ‖realBlockSlice blocks x k‖ ≤ ‖realBlockFilterProj blocks p x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
    classical
    simpa [realBlockFilterProj_apply, Equiv.symm_apply_apply, hp, realBlockSlice_apply] using
      norm_le_pi_norm (realBlockFilterProj blocks p x) (finSigmaFinEquiv ⟨k, j⟩)

/-- Spectral projection onto the expansive (`1 < modulus`) blocks of `blocks`. -/
@[expose] noncomputable def realBlockExpansiveProj :
    (Fin (∑ k, (blocks k).dim) → ℝ) →ₗ[ℝ] (Fin (∑ k, (blocks k).dim) → ℝ) :=
  realBlockFilterProj blocks fun b ↦ 1 < b.modulus

theorem realBlockExpansiveProj_def :
    realBlockExpansiveProj blocks = realBlockFilterProj blocks fun b ↦ 1 < b.modulus := rfl

/-- Spectral projection onto the unimodular (`modulus = 1`) blocks of `blocks`. -/
@[expose] noncomputable def realBlockUnimodularProj :
    (Fin (∑ k, (blocks k).dim) → ℝ) →ₗ[ℝ] (Fin (∑ k, (blocks k).dim) → ℝ) :=
  realBlockFilterProj blocks fun b ↦ b.modulus = 1

theorem realBlockUnimodularProj_def :
    realBlockUnimodularProj blocks = realBlockFilterProj blocks fun b ↦ b.modulus = 1 := rfl

/-- Spectral projection onto the contractive (`modulus < 1`) blocks of `blocks`. -/
@[expose] noncomputable def realBlockContractiveProj :
    (Fin (∑ k, (blocks k).dim) → ℝ) →ₗ[ℝ] (Fin (∑ k, (blocks k).dim) → ℝ) :=
  realBlockFilterProj blocks fun b ↦ b.modulus < 1

theorem realBlockContractiveProj_def :
    realBlockContractiveProj blocks = realBlockFilterProj blocks fun b ↦ b.modulus < 1 := rfl

section ProjAPI
variable (x : Fin (∑ k, (blocks k).dim) → ℝ)

/-- Block slice of `Matrix.realBlockExpansiveProj` keeps expansive blocks and zeros others. -/
@[simp] theorem realBlockSlice_realBlockExpansiveProj (k : Fin s) :
    realBlockSlice blocks (realBlockExpansiveProj blocks x) k =
      @ite _ (1 < (blocks k).modulus) (Classical.propDecidable _)
        (realBlockSlice blocks x k) 0 :=
  realBlockSlice_realBlockFilterProj blocks _ x k

/-- Block slice of `Matrix.realBlockUnimodularProj` keeps unimodular blocks and zeros others. -/
@[simp] theorem realBlockSlice_realBlockUnimodularProj (k : Fin s) :
    realBlockSlice blocks (realBlockUnimodularProj blocks x) k =
      @ite _ ((blocks k).modulus = 1) (Classical.propDecidable _)
        (realBlockSlice blocks x k) 0 :=
  realBlockSlice_realBlockFilterProj blocks _ x k

/-- Block slice of `Matrix.realBlockContractiveProj` keeps contractive blocks and zeros others. -/
@[simp] theorem realBlockSlice_realBlockContractiveProj (k : Fin s) :
    realBlockSlice blocks (realBlockContractiveProj blocks x) k =
      @ite _ ((blocks k).modulus < 1) (Classical.propDecidable _)
        (realBlockSlice blocks x k) 0 :=
  realBlockSlice_realBlockFilterProj blocks _ x k

@[simp] theorem realBlockExpansiveProj_idem :
    realBlockExpansiveProj blocks (realBlockExpansiveProj blocks x) =
      realBlockExpansiveProj blocks x := realBlockFilterProj_idem blocks _ x

@[simp] theorem realBlockUnimodularProj_idem :
    realBlockUnimodularProj blocks (realBlockUnimodularProj blocks x) =
      realBlockUnimodularProj blocks x := realBlockFilterProj_idem blocks _ x

@[simp] theorem realBlockContractiveProj_idem :
    realBlockContractiveProj blocks (realBlockContractiveProj blocks x) =
      realBlockContractiveProj blocks x := realBlockFilterProj_idem blocks _ x

@[simp] theorem realBlockExpansiveProj_unimodularProj :
    realBlockExpansiveProj blocks (realBlockUnimodularProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ h.1.ne' h.2) x

@[simp] theorem realBlockExpansiveProj_contractiveProj :
    realBlockExpansiveProj blocks (realBlockContractiveProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ not_lt.mpr h.1.le h.2) x

@[simp] theorem realBlockUnimodularProj_expansiveProj :
    realBlockUnimodularProj blocks (realBlockExpansiveProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ h.2.ne' h.1) x

@[simp] theorem realBlockUnimodularProj_contractiveProj :
    realBlockUnimodularProj blocks (realBlockContractiveProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ h.2.ne h.1) x

@[simp] theorem realBlockContractiveProj_expansiveProj :
    realBlockContractiveProj blocks (realBlockExpansiveProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ not_lt.mpr h.2.le h.1) x

@[simp] theorem realBlockContractiveProj_unimodularProj :
    realBlockContractiveProj blocks (realBlockUnimodularProj blocks x) = 0 :=
  realBlockFilterProj_comp_eq_zero blocks (fun _ h ↦ h.1.ne h.2) x

/-- The expansive, unimodular, and contractive block projections sum to the identity. -/
theorem realBlockExpansiveProj_add_unimodularProj_add_contractiveProj :
    realBlockExpansiveProj blocks x + realBlockUnimodularProj blocks x +
      realBlockContractiveProj blocks x = x :=
  ext_realBlockSlice fun k ↦ by
    rw [realBlockSlice_add, realBlockSlice_add, realBlockSlice_realBlockExpansiveProj,
      realBlockSlice_realBlockUnimodularProj, realBlockSlice_realBlockContractiveProj]
    rcases lt_trichotomy (blocks k).modulus 1 with hlt | heq | hgt
    · simp [hlt, hlt.ne, not_lt.mpr hlt.le]
    · simp [heq]
    · simp [hgt, hgt.ne', not_lt.mpr hgt.le]

/-- `Matrix.realBlockDiag` commutes with `Matrix.realBlockExpansiveProj`. -/
theorem realBlockDiag_mulVec_realBlockExpansiveProj :
    realBlockDiag blocks *ᵥ realBlockExpansiveProj blocks x =
      realBlockExpansiveProj blocks (realBlockDiag blocks *ᵥ x) :=
  realBlockDiag_mulVec_realBlockFilterProj blocks _ x

/-- `Matrix.realBlockDiag` commutes with `Matrix.realBlockUnimodularProj`. -/
theorem realBlockDiag_mulVec_realBlockUnimodularProj :
    realBlockDiag blocks *ᵥ realBlockUnimodularProj blocks x =
      realBlockUnimodularProj blocks (realBlockDiag blocks *ᵥ x) :=
  realBlockDiag_mulVec_realBlockFilterProj blocks _ x

/-- `Matrix.realBlockDiag` commutes with `Matrix.realBlockContractiveProj`. -/
theorem realBlockDiag_mulVec_realBlockContractiveProj :
    realBlockDiag blocks *ᵥ realBlockContractiveProj blocks x =
      realBlockContractiveProj blocks (realBlockDiag blocks *ᵥ x) :=
  realBlockDiag_mulVec_realBlockFilterProj blocks _ x

/-- `Matrix.realBlockExpansiveProj` does not increase the supremum norm. -/
theorem norm_realBlockExpansiveProj_le : ‖realBlockExpansiveProj blocks x‖ ≤ ‖x‖ :=
  norm_realBlockFilterProj_le blocks _ x

/-- `Matrix.realBlockUnimodularProj` does not increase the supremum norm. -/
theorem norm_realBlockUnimodularProj_le : ‖realBlockUnimodularProj blocks x‖ ≤ ‖x‖ :=
  norm_realBlockFilterProj_le blocks _ x

/-- `Matrix.realBlockContractiveProj` does not increase the supremum norm. -/
theorem norm_realBlockContractiveProj_le : ‖realBlockContractiveProj blocks x‖ ≤ ‖x‖ :=
  norm_realBlockFilterProj_le blocks _ x
end ProjAPI

section InvProjAPI
variable (x : Fin (∑ k, (blocks k).dim) → ℝ)

/-- `(Matrix.realBlockDiag blocks)⁻¹` commutes with `Matrix.realBlockExpansiveProj`. -/
theorem realBlockDiag_inv_mulVec_realBlockExpansiveProj
    (hunit : ∀ k, IsUnit (blocks k).matrix) :
    (realBlockDiag blocks)⁻¹ *ᵥ realBlockExpansiveProj blocks x =
      realBlockExpansiveProj blocks ((realBlockDiag blocks)⁻¹ *ᵥ x) :=
  realBlockDiag_inv_mulVec_realBlockFilterProj blocks hunit _ x

/-- `(Matrix.realBlockDiag blocks)⁻¹` commutes with `Matrix.realBlockUnimodularProj`. -/
theorem realBlockDiag_inv_mulVec_realBlockUnimodularProj
    (hunit : ∀ k, IsUnit (blocks k).matrix) :
    (realBlockDiag blocks)⁻¹ *ᵥ realBlockUnimodularProj blocks x =
      realBlockUnimodularProj blocks ((realBlockDiag blocks)⁻¹ *ᵥ x) :=
  realBlockDiag_inv_mulVec_realBlockFilterProj blocks hunit _ x

/-- `(Matrix.realBlockDiag blocks)⁻¹` commutes with `Matrix.realBlockContractiveProj`. -/
theorem realBlockDiag_inv_mulVec_realBlockContractiveProj
    (hunit : ∀ k, IsUnit (blocks k).matrix) :
    (realBlockDiag blocks)⁻¹ *ᵥ realBlockContractiveProj blocks x =
      realBlockContractiveProj blocks ((realBlockDiag blocks)⁻¹ *ᵥ x) :=
  realBlockDiag_inv_mulVec_realBlockFilterProj blocks hunit _ x
end InvProjAPI

/-- Each expansive block slice has supremum norm bounded by `‖realBlockExpansiveProj blocks x‖`. -/
theorem norm_realBlockSlice_le_realBlockExpansiveProj {k : Fin s} (hk : 1 < (blocks k).modulus)
    (x : Fin (∑ j, (blocks j).dim) → ℝ) :
    ‖realBlockSlice blocks x k‖ ≤ ‖realBlockExpansiveProj blocks x‖ :=
  norm_realBlockSlice_le_realBlockFilterProj blocks hk x

/-- The expansive projection of `((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x` decays to `0` as `n → ∞`. -/
theorem tendsto_norm_realBlockExpansiveProj_inv_pow (hunit : ∀ k, IsUnit (blocks k).matrix)
    (x : Fin (∑ k, (blocks k).dim) → ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ‖realBlockExpansiveProj blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x)‖)
      Filter.atTop (nhds 0) := by
  classical
  let term : Fin s → ℕ → ℝ := fun k n ↦
    if 1 < (blocks k).modulus then ‖((blocks k).matrix⁻¹ ^ n) *ᵥ realBlockSlice blocks x k‖ else 0
  have hterm_nn : ∀ k n, 0 ≤ term k n := fun k n ↦ by dsimp [term]; split_ifs <;> positivity
  have hle : ∀ n : ℕ, ‖realBlockExpansiveProj blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x)‖ ≤
      ∑ k : Fin s, term k n := fun n ↦ by
    have hgnn : 0 ≤ ∑ k : Fin s, term k n := Finset.sum_nonneg fun k _ ↦ hterm_nn k n
    refine (pi_norm_le_iff_of_nonneg hgnn).mpr fun i ↦ ?_
    let p := finSigmaFinEquiv.symm i
    have hi : i = finSigmaFinEquiv p := (finSigmaFinEquiv.apply_symm_apply i).symm
    rw [realBlockExpansiveProj_def, realBlockFilterProj_apply]
    split_ifs with hp
    · have h1 : ‖(((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x) i‖ ≤
          ‖realBlockSlice blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x) p.1‖ := by
        simpa [hi, realBlockSlice_apply] using
          norm_le_pi_norm (realBlockSlice blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x) p.1) p.2
      rw [realBlockDiag_inv_pow_mulVec blocks hunit n x p.1] at h1
      have htp : ‖((blocks p.1).matrix⁻¹ ^ n) *ᵥ realBlockSlice blocks x p.1‖ = term p.1 n := by
        dsimp [term]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      exact (htp ▸ h1).trans (Finset.single_le_sum (f := fun k ↦ term k n)
        (fun k _ ↦ hterm_nn k n) (Finset.mem_univ p.1))
    · simpa using hgnn
  have hterm_zero : ∀ k : Fin s, Filter.Tendsto (fun n : ℕ ↦ term k n) Filter.atTop (nhds 0) := by
    intro k; dsimp [term]; by_cases h : 1 < (blocks k).modulus
    · simpa [h] using tendsto_realJordanBlockSpec_inv_pow_mulVec_norm h (realBlockSlice blocks x k)
    · simp [h]
  have hsum_zero : ∀ t : Finset (Fin s),
      Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ t, term k n) Filter.atTop (nhds 0) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hkt ih =>
      have hadd := (hterm_zero k).add ih
      rw [add_zero] at hadd
      simpa [Finset.sum_insert hkt] using hadd
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (hsum_zero Finset.univ)

end SpectralProjections

/-! ### 3. Concrete low-dimensional non-vacuity witnesses -/

section Witnesses

/-- Concrete `Fin 2` rotation-matrix witness: `[[0, 1], [-1, 0]]` is already in real Jordan form
`realJordanBlockTwo 0 1 1` with purely unimodular spectral projection. -/
private theorem realJordanForm_rotation_fin_two_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![-1, 0]]
    let blocks : Fin 1 → RealJordanBlockSpec := ![RealJordanBlockSpec.complex 0 1 1]
    ∃ (hdim : ∑ k : Fin 1, (blocks k).dim = 2),
      (∀ k, (blocks k).IsWellFormed) ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ∧
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * R * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
          Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) ∧
        (∀ x : Fin (∑ k, (blocks k).dim) → ℝ,
          realBlockUnimodularProj blocks x = x ∧
            realBlockExpansiveProj blocks x = 0 ∧
            realBlockContractiveProj blocks x = 0) := by
  intro R blocks
  have hdim : ∑ k : Fin 1, (blocks k).dim = 2 := by simp [blocks]
  have hwf : ∀ k, (blocks k).IsWellFormed := fun k ↦ by fin_cases k; simp [blocks]
  have hconj : (1 : Matrix (Fin 2) (Fin 2) ℝ) * R * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      Matrix.reindex (finCongr hdim) (finCongr hdim) (realBlockDiag blocks) := by
    rw [Matrix.one_mul, Matrix.inv_eq_right_inv (Matrix.one_mul 1), Matrix.mul_one]
    ext i j
    have heq (a : Fin 2) : finSigmaFinEquiv (⟨(0 : Fin 1), a⟩ : Σ k : Fin 1, Fin (blocks k).dim) =
        (finCongr hdim).symm a := by fin_cases a <;> rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, ← heq i, ← heq j,
      realBlockDiag_apply_equiv_self blocks 0 i j]
    fin_cases i <;> fin_cases j <;> simp [R, blocks]
  have hmod : (blocks 0).modulus = 1 := by simp [blocks]
  refine ⟨hdim, hwf, by simp, hconj, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · exact ext_realBlockSlice fun k ↦ by
      fin_cases k; rw [realBlockSlice_realBlockUnimodularProj]; simp [hmod]
  · exact ext_realBlockSlice fun k ↦ by
      fin_cases k; rw [realBlockSlice_realBlockExpansiveProj, realBlockSlice_zero]; simp [hmod]
  · exact ext_realBlockSlice fun k ↦ by
      fin_cases k; rw [realBlockSlice_realBlockContractiveProj, realBlockSlice_zero]; simp [hmod]

/-- Concrete `Fin 3` mixed block-diagonal witness with nontrivial expansive (`modulus = 2`) and
contractive (`modulus = √(1/2) < 1`) projections, vanishing unimodular projection, and inverse
power decay on the expansive subspace. -/
private theorem realBlockProj_mixed_fin_three_witness :
    let blocks : Fin 2 → RealJordanBlockSpec :=
      ![RealJordanBlockSpec.real 2 1, RealJordanBlockSpec.complex (1 / 2) (1 / 2) 1]
    let x : Fin (∑ k, (blocks k).dim) → ℝ := fun i ↦ (i.1 : ℝ) + 1
    (∀ k, (blocks k).IsWellFormed) ∧
      (∀ k, IsUnit (blocks k).matrix) ∧
      1 ≤ |(realBlockDiag blocks).det| ∧
      realBlockExpansiveProj blocks x ≠ 0 ∧
      realBlockContractiveProj blocks x ≠ 0 ∧
      realBlockUnimodularProj blocks x = 0 ∧
      realBlockExpansiveProj blocks x + realBlockContractiveProj blocks x = x ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ‖realBlockExpansiveProj blocks (((realBlockDiag blocks)⁻¹ ^ n) *ᵥ x)‖)
        Filter.atTop (nhds 0) := by
  intro blocks x
  have hwf : ∀ k, (blocks k).IsWellFormed := fun k ↦ by fin_cases k <;> simp [blocks]
  have hmod0 : 1 < (blocks 0).modulus := by simp [blocks]
  have hmod1 : (blocks 1).modulus < 1 := by
    simp only [blocks, Matrix.cons_val_one, Matrix.cons_val_zero,
      RealJordanBlockSpec.modulus_complex]
    rw [Real.sqrt_lt' one_pos]; norm_num
  have hdet : (realBlockDiag blocks).det = 1 := by
    rw [det_realBlockDiag, Fin.prod_univ_two, det_realJordanBlockSpec_matrix,
      det_realJordanBlockSpec_matrix]
    simp only [blocks, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hunit : ∀ k, IsUnit (blocks k).matrix :=
    (isUnit_realBlockDiag_iff blocks).mp
      ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one))
  have hne (p : RealJordanBlockSpec → Prop) (k : Fin 2) (hp : p (blocks k)) :
      realBlockFilterProj blocks p x ≠ 0 := fun h0 ↦ by
    let j0 : Fin (blocks k).dim := ⟨0, (hwf k).dim_pos⟩
    have hs := congrFun (congrArg (fun v ↦ realBlockSlice blocks v k) h0) j0
    rw [realBlockSlice_realBlockFilterProj, realBlockSlice_zero] at hs
    simp only [hp, ↓reduceIte, realBlockSlice_apply, Pi.zero_apply, x] at hs
    linarith [Nat.cast_nonneg (α := ℝ)
      (finSigmaFinEquiv (⟨k, j0⟩ : Σ j : Fin 2, Fin (blocks j).dim)).1]
  have hPu_eq : realBlockUnimodularProj blocks x = 0 := ext_realBlockSlice fun k ↦ by
    fin_cases k
    · simp [realBlockSlice_realBlockUnimodularProj, realBlockSlice_zero, hmod0.ne']
    · simp [realBlockSlice_realBlockUnimodularProj, realBlockSlice_zero, hmod1.ne]
  have hsum : realBlockExpansiveProj blocks x + realBlockContractiveProj blocks x = x := by
    have h := realBlockExpansiveProj_add_unimodularProj_add_contractiveProj blocks x
    rwa [hPu_eq, add_zero] at h
  exact ⟨hwf, hunit, by rw [hdet, abs_one], hne _ 0 hmod0, hne _ 1 hmod1, hPu_eq, hsum,
    tendsto_norm_realBlockExpansiveProj_inv_pow blocks hunit x⟩

end Witnesses

end PaperLib.Matrix
