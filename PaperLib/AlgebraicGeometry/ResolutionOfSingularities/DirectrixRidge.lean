module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronGeometry

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Directrix and Arbitrary-Field Ridge Theorem in `ℙ²_k`

This module provides the directrix and projective ridge engine for Cossart–Piltant's
characteristic-free embedded resolution of 3-dimensional hypersurface singularities:

1. **Directrix `Dir(F)` and `τ`-invariant** (`lipLinF`, `translationSpace`, `directrix`, `tau`),
   defined via the translation-invariance characterization `F(X + T·v) = F(X)` so that the
   universal property `F ∈ k[W] ↔ Dir(F) ≤ W` holds over **every** field `k` (including
   imperfect fields of positive characteristic).
2. **Arbitrary-Field Ridge Theorem in `ℙ²_k`** (`ridge_theorem_affine`, `ridge_theorem_proj2`,
   `not_dehomog2_mem_max_pow_of_tau_eq_three`, `eq_span_rational_of_tau_eq_two`): for ANY
   field `k`, ANY nonzero homogeneous form `F ∈ k[X₀, X₁, X₂]` of degree `m ≥ 1`, and ANY
   maximal ideal `𝔪` of an affine chart of `ℙ²_k` with `dehomog F ∈ 𝔪^m`, every linear form in
   `Dir(F)` lies in `𝔪`. In particular, `τ(F) = 3` forbids any multiplicity-`m` point on `ℙ²_k`,
   and `τ(F) = 2` forces any multiplicity-`m` point to be the unique `k`-rational point cut out
   by `Dir(F)` (no residue field extension).
-/

namespace AlgebraicGeometry

open IsLocalRing MvPolynomial

public section

/-! ### 1. Directrix and `τ`-Invariant over Arbitrary Fields -/

section DirectrixAndRidge

variable {k : Type*} [Field k]

/-- The linear form `L 0 · X₀ + L 1 · X₁ + L 2 · X₂` in `R[X₀, X₁, X₂]`. -/
@[expose] noncomputable def lipLinF {R : Type*} [CommSemiring R] (L : Fin 3 → R) :
    MvPolynomial (Fin 3) R :=
  ∑ i : Fin 3, C (L i) * X i

@[simp]
theorem linForm_zero {R : Type*} [CommSemiring R] : lipLinF (0 : Fin 3 → R) = 0 := by
  simp [lipLinF]

theorem linForm_isHomogeneous {R : Type*} [CommSemiring R] (L : Fin 3 → R) :
    (lipLinF L).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa [zero_add] using (isHomogeneous_C (Fin 3) (L i)).mul (isHomogeneous_X R i)

/-- The translation (vertex) subspace `{v ∈ k³ | F(X + T·v) = F(X)}` of `F ∈ k[X₀, X₁, X₂]`. -/
noncomputable def translationSpace (F : MvPolynomial (Fin 3) k) : Submodule k (Fin 3 → k) where
  carrier := {v |
    aeval (fun i : Fin 3 ↦ (X (Sum.inl i) : MvPolynomial (Fin 3 ⊕ Unit) k) +
      C (v i) * X (Sum.inr ())) F =
    aeval (fun i : Fin 3 ↦ (X (Sum.inl i) : MvPolynomial (Fin 3 ⊕ Unit) k)) F}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    let ψ : MvPolynomial (Fin 3 ⊕ Unit) k →ₐ[k] MvPolynomial (Fin 3 ⊕ Unit) k :=
      aeval (Sum.elim (fun i ↦ X (Sum.inl i) + C (w i) * X (Sum.inr ())) (fun _ ↦ X (Sum.inr ())))
    have h1 := congrArg ψ hv
    have hL : ψ (aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C (v i) * X (Sum.inr ())) F) =
        aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C ((v + w) i) * X (Sum.inr ())) F := by
      rw [← AlgHom.comp_apply]; congr 1; ext i
      rw [AlgHom.comp_apply, aeval_X, aeval_X, map_add, map_mul, algHom_C, algebraMap_eq,
        Pi.add_apply, map_add]
      dsimp only [ψ]; rw [aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [add_mul, add_comm (C (v i) * _), ← add_assoc]
    have hR : ψ (aeval (fun i : Fin 3 ↦ X (Sum.inl i)) F) =
        aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C (w i) * X (Sum.inr ())) F := by
      rw [← AlgHom.comp_apply]; congr 1; ext i; simp [ψ]
    rw [hL, hR] at h1; exact h1.trans hw
  smul_mem' c {v} hv := by
    let ψ : MvPolynomial (Fin 3 ⊕ Unit) k →ₐ[k] MvPolynomial (Fin 3 ⊕ Unit) k :=
      aeval (Sum.elim (fun i ↦ X (Sum.inl i)) (fun _ ↦ C c * X (Sum.inr ())))
    have h1 := congrArg ψ hv
    have hL : ψ (aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C (v i) * X (Sum.inr ())) F) =
        aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C ((c • v) i) * X (Sum.inr ())) F := by
      rw [← AlgHom.comp_apply]; congr 1; ext i
      rw [AlgHom.comp_apply, aeval_X, aeval_X, map_add, map_mul, algHom_C, algebraMap_eq,
        Pi.smul_apply, smul_eq_mul, map_mul]
      dsimp only [ψ]; rw [aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [mul_comm (C c) (C (v i)), mul_assoc]
    have hR : ψ (aeval (fun i : Fin 3 ↦ X (Sum.inl i)) F) =
        aeval (fun i : Fin 3 ↦ X (Sum.inl i)) F := by
      rw [← AlgHom.comp_apply]; congr 1; ext i; simp [ψ]
    rwa [hL, hR] at h1

/-- The directrix `Dir(F) ≤ k³`: the minimal subspace of linear forms in which `F` can be
written, defined as the orthogonal complement of `translationSpace F`. -/
noncomputable def directrix (F : MvPolynomial (Fin 3) k) : Submodule k (Fin 3 → k) where
  carrier := {L | ∀ v ∈ translationSpace F, ∑ i : Fin 3, L i * v i = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' {a b} ha hb v hv := by simp [add_mul, Finset.sum_add_distrib, ha v hv, hb v hv]
  smul_mem' c {a} ha v hv := by simp [mul_assoc, ← Finset.mul_sum, ha v hv]

/-- The invariant `τ(F) := dim_k Dir(F) ∈ {0, 1, 2, 3}`. -/
noncomputable def tau (F : MvPolynomial (Fin 3) k) : ℕ :=
  Module.finrank k (directrix F)

private noncomputable def dotDual :
    (Fin 3 → k) ≃ₗ[k] Module.Dual k (Fin 3 → k) :=
  LinearEquiv.ofLinearMap
    { toFun := fun L ↦
        { toFun := fun v ↦ ∑ i : Fin 3, L i * v i
          map_add' := fun v w ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by simp [mul_left_comm, ← Finset.mul_sum] }
      map_add' := fun a b ↦ by ext v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by ext v; simp [mul_assoc, ← Finset.mul_sum] }
    { toFun := fun φ i ↦ φ (Pi.single i 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by
      apply LinearMap.ext; intro φ; apply LinearMap.ext; intro v
      change ∑ i : Fin 3, φ (Pi.single i (1 : k)) * v i = φ v
      have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : k) := by
        ext j; simp [Pi.single_apply]
      conv_rhs => rw [hv]
      simp [map_sum, map_smul, mul_comm])
    (by
      apply LinearMap.ext; intro L; ext i
      change ∑ j : Fin 3, L j * (Pi.single i (1 : k) : Fin 3 → k) j = L i
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]; simp)

theorem tau_add_finrank_translationSpace (F : MvPolynomial (Fin 3) k) :
    tau F + Module.finrank k (translationSpace F) = 3 := by
  have h1 : Module.finrank k (directrix F) =
      Module.finrank k (translationSpace F).dualAnnihilator := by
    have heq : (directrix F).map ((dotDual (k := k))).toLinearMap =
        (translationSpace F).dualAnnihilator := by
      ext φ; rw [Submodule.mem_map, Submodule.mem_dualAnnihilator]
      constructor
      · rintro ⟨L, hL, rfl⟩ v hv; exact hL v hv
      · intro hφ
        refine ⟨((dotDual (k := k))).symm φ, fun v hv ↦ ?_, ((dotDual (k := k))).apply_symm_apply φ⟩
        have hdot : ∑ i : Fin 3, ((dotDual (k := k))).symm φ i * v i = φ v := by
          change (dotDual (k := k)) (((dotDual (k := k))).symm φ) v = φ v
          rw [((dotDual (k := k))).apply_symm_apply]
        rw [hdot]; exact hφ v hv
    rw [← heq]
    exact (LinearEquiv.finrank_map_eq ((dotDual (k := k))) (directrix F)).symm
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (translationSpace F)
  simp only [Module.finrank_fin_fun] at h2
  unfold tau; omega

theorem tau_le_three (F : MvPolynomial (Fin 3) k) : tau F ≤ 3 := by
  have := tau_add_finrank_translationSpace F; omega

private lemma coeff_eq_zero_of_trans_unit (G : MvPolynomial (Fin 3) k)
    (i : Fin 3)
    (hGeq : aeval (fun j : Fin 3 ↦ (X (Sum.inl j) : MvPolynomial (Fin 3 ⊕ Unit) k) +
        if j = i then X (Sum.inr ()) else 0) G =
      aeval (fun j : Fin 3 ↦ (X (Sum.inl j) : MvPolynomial (Fin 3 ⊕ Unit) k)) G) :
    ∀ s ∈ G.support, s i = 0 := by
  classical
  let spec : MvPolynomial (Fin 3 ⊕ Unit) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval (Sum.elim (fun j ↦ if j = i then 0 else X j) (fun _ ↦ X i))
  have hspec := congrArg spec hGeq
  have hSL : spec (aeval (fun j : Fin 3 ↦ X (Sum.inl j) +
      if j = i then X (Sum.inr ()) else 0) G) = G := by
    rw [← AlgHom.comp_apply]
    have : spec.comp (aeval (fun j : Fin 3 ↦ X (Sum.inl j) +
        if j = i then X (Sum.inr ()) else 0)) = AlgHom.id k _ := by
      ext j; simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, map_add]
      split_ifs with hji <;> simp [spec, hji]
    rw [this]; rfl
  have hSR : spec (aeval (fun j : Fin 3 ↦ X (Sum.inl j)) G) =
      aeval (fun j : Fin 3 ↦ if j = i then 0 else X j) G := by
    rw [← AlgHom.comp_apply]; congr 1; ext j; simp [spec]
  rw [hSL, hSR] at hspec
  intro s hs
  by_contra hsi
  apply mem_support_iff.mp hs
  rw [hspec, G.as_sum, map_sum, coeff_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  by_cases hti : t i = 0
  · have hne : t ≠ s := fun h ↦ hsi (h ▸ hti)
    have hprod : (t.prod fun j m ↦ (if j = i then (0 : MvPolynomial (Fin 3) k) else X j) ^ m) =
        t.prod fun j m ↦ X j ^ m :=
      Finsupp.prod_congr fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ (Finsupp.mem_support_iff.mp hj) (h ▸ hti)
        simp [hji]
    rw [hprod, ← monomial_eq, coeff_monomial]; simp [hne]
  · have h0 : (t.prod fun j m ↦ (if j = i then (0 : MvPolynomial (Fin 3) k) else X j) ^ m) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hti) (by simp [zero_pow hti])
    rw [h0, mul_zero]; rfl

private lemma trans_coord_change
    (B v : Fin 3 → Fin 3 → k)
    (hBv : ∀ j i : Fin 3, ∑ r : Fin 3, B j r * v i r = if j = i then 1 else 0)
    (G : MvPolynomial (Fin 3) k) (i : Fin 3)
    (hvt : v i ∈ translationSpace (aeval (fun j : Fin 3 ↦ lipLinF (B j)) G)) :
    aeval (fun j : Fin 3 ↦ (X (Sum.inl j) : MvPolynomial (Fin 3 ⊕ Unit) k) +
        if j = i then X (Sum.inr ()) else 0) G =
      aeval (fun j : Fin 3 ↦ (X (Sum.inl j) : MvPolynomial (Fin 3 ⊕ Unit) k)) G := by
  let fwd : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
    aeval (fun j : Fin 3 ↦ lipLinF (B j))
  let eExt : MvPolynomial (Fin 3 ⊕ Unit) k →ₐ[k] MvPolynomial (Fin 3 ⊕ Unit) k :=
    aeval (Sum.elim (fun r ↦ ∑ j : Fin 3, C (v j r) * X (Sum.inl j)) (fun _ ↦ X (Sum.inr ())))
  have h1 := congrArg eExt hvt
  have hcol (j l : Fin 3) : ∑ r : Fin 3, C (B j r * v l r) * X (Sum.inl l) =
      (if j = l then X (Sum.inl l) else (0 : MvPolynomial (Fin 3 ⊕ Unit) k)) := by
    rw [← Finset.sum_mul, ← map_sum, hBv]; split_ifs <;> simp
  have hL : eExt (aeval (fun r : Fin 3 ↦ X (Sum.inl r) + C (v i r) * X (Sum.inr ()))
      (fwd G)) = aeval (fun j : Fin 3 ↦ X (Sum.inl j) +
        if j = i then X (Sum.inr ()) else 0) G := by
    change ((eExt.comp (aeval (fun r : Fin 3 ↦ X (Sum.inl r) + C (v i r) * X (Sum.inr ())))).comp
      fwd) G = _
    refine AlgHom.congr_fun ?_ G; apply MvPolynomial.algHom_ext; intro j
    dsimp only [fwd]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, aeval_X, lipLinF, map_sum, map_sum]
    have hterm (r : Fin 3) : eExt ((aeval (fun r : Fin 3 ↦ X (Sum.inl r) +
        C (v i r) * X (Sum.inr ()))) (C (B j r) * X r)) =
        (∑ l : Fin 3, C (B j r * v l r) * X (Sum.inl l)) +
          C (B j r * v i r) * X (Sum.inr ()) := by
      rw [map_mul, map_mul, aeval_C, algebraMap_eq, aeval_X, map_add, map_mul, aeval_C,
        algebraMap_eq, aeval_C, algebraMap_eq]
      dsimp only [eExt]; rw [aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr, mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring)
        (by rw [map_mul]; ring)
    simp_rw [hterm]; rw [Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_comm]; simp_rw [hcol]; simp
    · rw [← Finset.sum_mul, ← map_sum, hBv]; split_ifs <;> simp
  have hR : eExt (aeval (fun r : Fin 3 ↦ X (Sum.inl r)) (fwd G)) =
      aeval (fun j : Fin 3 ↦ X (Sum.inl j)) G := by
    change ((eExt.comp (aeval (fun r : Fin 3 ↦ X (Sum.inl r)))).comp fwd) G = _
    refine AlgHom.congr_fun ?_ G; apply MvPolynomial.algHom_ext; intro j
    dsimp only [fwd]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, aeval_X, lipLinF, map_sum, map_sum]
    have hterm (r : Fin 3) : eExt ((aeval (fun r : Fin 3 ↦ X (Sum.inl r)))
        (C (B j r) * X r)) = ∑ l : Fin 3, C (B j r * v l r) * X (Sum.inl l) := by
      rw [map_mul, map_mul, aeval_C, algebraMap_eq, aeval_X, aeval_C, algebraMap_eq]
      dsimp only [eExt]; rw [aeval_X, Sum.elim_inl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]; simp_rw [hcol]; simp
  rwa [hL, hR] at h1

private lemma fwd_comp_inv_eq_id (B v : Fin 3 → Fin 3 → k)
    (hvB : ∀ s r : Fin 3, ∑ j : Fin 3, B j s * v j r = if s = r then 1 else 0) :
    (aeval (fun j : Fin 3 ↦ lipLinF (B j))).comp
      (aeval (fun r : Fin 3 ↦ ∑ j : Fin 3, C (v j r) * X j)) =
      AlgHom.id k (MvPolynomial (Fin 3) k) := by
  apply MvPolynomial.algHom_ext; intro r
  rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_sum]
  have hterm1 (j : Fin 3) : (aeval (fun j : Fin 3 ↦ lipLinF (B j))) (C (v j r) * X j) =
      ∑ s : Fin 3, C (B j s * v j r) * X s := by
    rw [map_mul, aeval_C, algebraMap_eq, aeval_X, lipLinF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [map_mul]; ring
  simp_rw [hterm1]; rw [Finset.sum_comm]
  have hcol (s : Fin 3) : ∑ j : Fin 3, C (B j s * v j r) * X s =
      (if s = r then X s else (0 : MvPolynomial (Fin 3) k)) := by
    rw [← Finset.sum_mul, ← map_sum, hvB]; split_ifs <;> simp
  simp_rw [hcol]; simp

private lemma exists_basis_extending (W : Submodule k (Fin 3 → k)) :
    ∃ (B : Module.Basis (Fin 3) k (Fin 3 → k)) (S : Finset (Fin 3)),
      (∀ j ∈ S, B j ∈ W) ∧ (∀ L ∈ W, L = ∑ j ∈ S, B.repr L j • B j) := by
  classical
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let bW := Module.finBasis k W
  let bW' := Module.finBasis k W'
  have hdim : Module.finrank k W + Module.finrank k W' = 3 := by
    have h := Submodule.finrank_add_eq_of_isCompl hW'
    simpa [Module.finrank_fin_fun] using h
  let eIdx : Fin (Module.finrank k W) ⊕ Fin (Module.finrank k W') ≃ Fin 3 :=
    finSumFinEquiv.trans (finCongr hdim)
  let B : Module.Basis (Fin 3) k (Fin 3 → k) :=
    ((bW.prod bW').map (Submodule.prodEquivOfIsCompl W W' hW')).reindex eIdx
  have hB_inl (a : Fin (Module.finrank k W)) : B (eIdx (Sum.inl a)) = (bW a : Fin 3 → k) := by
    simp [B]
  let S : Finset (Fin 3) := Finset.univ.image (fun a : Fin (Module.finrank k W) ↦ eIdx (Sum.inl a))
  refine ⟨B, S, ?_, ?_⟩
  · intro j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    rw [hB_inl]; exact (bW a).2
  · intro L hL
    have h0 : (∑ a : Fin (Module.finrank k W),
        (bW.repr ⟨L, hL⟩ a) • B (eIdx (Sum.inl a))) = L := by
      have h1 := congrArg Subtype.val (bW.sum_repr ⟨L, hL⟩)
      rw [Submodule.coe_sum] at h1
      simpa [hB_inl] using h1
    have hcoeff (a : Fin (Module.finrank k W)) :
        B.repr L (eIdx (Sum.inl a)) = bW.repr ⟨L, hL⟩ a := by
      conv_lhs => rw [← h0]
      rw [map_sum]
      have hsum : (∑ a' : Fin (Module.finrank k W),
          B.repr ((bW.repr ⟨L, hL⟩ a') • B (eIdx (Sum.inl a')))) (eIdx (Sum.inl a)) =
          ∑ a' : Fin (Module.finrank k W),
            (B.repr ((bW.repr ⟨L, hL⟩ a') • B (eIdx (Sum.inl a')))) (eIdx (Sum.inl a)) :=
        map_sum (Finsupp.applyAddHom (M := k) (eIdx (Sum.inl a))) _ _
      rw [hsum]
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, B.repr_self,
        Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
      simp
    have hS : ∑ j ∈ S, B.repr L j • B j =
        ∑ a : Fin (Module.finrank k W), B.repr L (eIdx (Sum.inl a)) • B (eIdx (Sum.inl a)) :=
      Finset.sum_image fun _ _ _ _ h ↦ Sum.inl.inj (eIdx.injective h)
    rw [hS]; simp_rw [hcoeff]; exact h0.symm

/-- Universal property of `directrix F`: `F` lies in the `k`-subalgebra generated by `W`
if and only if `directrix F ≤ W`. Works over EVERY field `k` (arbitrary characteristic). -/
theorem mem_adjoin_linForm_iff (F : MvPolynomial (Fin 3) k) (W : Submodule k (Fin 3 → k)) :
    F ∈ Algebra.adjoin k (lipLinF '' (W : Set (Fin 3 → k))) ↔ directrix F ≤ W := by
  constructor
  · intro hF L hL
    have hperp : ∀ v : Fin 3 → k, (∀ w ∈ W, ∑ i : Fin 3, w i * v i = 0) →
        v ∈ translationSpace F := fun v hv ↦ by
      refine Algebra.adjoin_induction ?_
        (fun c ↦ by
          change aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C (v i) * X (Sum.inr ())) (C c) =
            aeval (fun i : Fin 3 ↦ X (Sum.inl i)) (C c)
          simp)
        (fun x y _ _ hx hy ↦ by
          change aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C (v i) * X (Sum.inr ())) (x + y) =
            aeval (fun i : Fin 3 ↦ X (Sum.inl i)) (x + y)
          rw [map_add, map_add, hx, hy])
        (fun x y _ _ hx hy ↦ by
          change aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C (v i) * X (Sum.inr ())) (x * y) =
            aeval (fun i : Fin 3 ↦ X (Sum.inl i)) (x * y)
          rw [map_mul, map_mul, hx, hy]) hF
      rintro _ ⟨w, hw, rfl⟩
      change aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C (v i) * X (Sum.inr ())) (lipLinF w) =
        aeval (fun i : Fin 3 ↦ X (Sum.inl i)) (lipLinF w)
      simp only [lipLinF, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, mul_add,
        Finset.sum_add_distrib]
      have h0 : ∑ i : Fin 3,
          (C (w i) : MvPolynomial (Fin 3 ⊕ Unit) k) * (C (v i) * X (Sum.inr ())) = 0 := by
        have h1 : ∑ i : Fin 3,
            (C (w i) : MvPolynomial (Fin 3 ⊕ Unit) k) * (C (v i) * X (Sum.inr ())) =
            C (∑ i : Fin 3, w i * v i) * X (Sum.inr ()) := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul]; ring
        rw [h1, hv w hw, map_zero, zero_mul]
      rw [h0, add_zero]
    let U : Submodule k (Module.Dual k (Fin 3 → k)) := W.map ((dotDual (k := k))).toLinearMap
    have hmem : (dotDual (k := k)) L ∈ U.dualCoannihilator.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      exact hL v (hperp v fun w hw ↦ hv ((dotDual (k := k)) w) ⟨w, hw, rfl⟩)
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem
    obtain ⟨w, hw, hweq⟩ := hmem
    exact ((dotDual (k := k))).injective hweq ▸ hw
  · intro hle
    classical
    obtain ⟨B, S, hBW, hWrep⟩ := exists_basis_extending W
    let v : Fin 3 → Fin 3 → k := fun i r ↦ B.repr (Pi.single r 1) i
    have hBv (j i : Fin 3) : ∑ r : Fin 3, B j r * v i r = if j = i then 1 else 0 := by
      have h1 : B j = ∑ r : Fin 3, B j r • Pi.single r (1 : k) := by
        ext s; simp [Pi.single_apply]
      have h2 := congrArg (fun x ↦ B.repr x i) h1
      rw [map_sum] at h2
      have hsum : (∑ r : Fin 3, B.repr (B j r • Pi.single r (1 : k))) i =
          ∑ r : Fin 3, (B.repr (B j r • Pi.single r (1 : k))) i := by
        simp only [Fin.sum_univ_three, Finsupp.add_apply]
      rw [hsum] at h2
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, B.repr_self,
        Finsupp.single_apply] at h2
      simpa [v, eq_comm] using h2.symm
    have hvB (s r : Fin 3) : ∑ j : Fin 3, B j s * v j r = if s = r then 1 else 0 := by
      have h1 := congrArg (fun f : Fin 3 → k ↦ f s) (B.sum_repr (Pi.single r (1 : k)))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
      simpa [v, mul_comm, eq_comm] using h1
    let fwd : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
      aeval (fun j : Fin 3 ↦ lipLinF (B j))
    let inv : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k :=
      aeval (fun r : Fin 3 ↦ ∑ j : Fin 3, C (v j r) * X j)
    have hfwd_inv : fwd.comp inv = AlgHom.id k _ := fwd_comp_inv_eq_id (fun j ↦ B j) v hvB
    let G := inv F
    have hF_eq : F = fwd G := by
      change F = (fwd.comp inv) F; rw [hfwd_inv]; rfl
    have hv_trans (i : Fin 3) (hi : i ∉ S) : v i ∈ translationSpace F := by
      have hv_perp : ∀ L ∈ directrix F, ∑ r : Fin 3, L r * v i r = 0 := fun L hL ↦ by
        conv_lhs => rw [hWrep L (hle hL)]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hne : a ≠ i := fun h ↦ hi (h ▸ ha)
        have hsum : ∑ r : Fin 3, B.repr L a * B a r * v i r =
            B.repr L a * ∑ r : Fin 3, B a r * v i r := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hsum, hBv]; split_ifs with h
        · exact absurd h hne
        · simp
      have hmem : v i ∈ (translationSpace F).dualAnnihilator.dualCoannihilator := by
        rw [Submodule.mem_dualCoannihilator]
        intro φ hφ
        rw [Submodule.mem_dualAnnihilator] at hφ
        have hL : dotDual.symm φ ∈ directrix F := fun w hw ↦ by
          have hdot : ∑ r : Fin 3, (dotDual (k := k)).symm φ r * w r = φ w := by
            change dotDual (dotDual.symm φ) w = φ w; rw [dotDual.apply_symm_apply]
          rw [hdot]; exact hφ w hw
        have h0 := hv_perp _ hL
        have hdot : ∑ r : Fin 3, (dotDual (k := k)).symm φ r * v i r = φ (v i) := by
          change dotDual (dotDual.symm φ) (v i) = φ (v i); rw [dotDual.apply_symm_apply]
        exact hdot ▸ h0
      rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hmem
    have hG_zero (i : Fin 3) (hi : i ∉ S) : ∀ s ∈ G.support, s i = 0 :=
      coeff_eq_zero_of_trans_unit G i
        (trans_coord_change (fun j ↦ B j) v hBv G i (hF_eq ▸ hv_trans i hi))
    rw [hF_eq, G.as_sum, map_sum]
    refine Subalgebra.sum_mem _ fun s hs ↦ ?_
    rw [show fwd (monomial s (G.coeff s)) =
        C (G.coeff s) * s.prod (fun j m ↦ (lipLinF (B j)) ^ m) by
      dsimp only [fwd]; rw [aeval_monomial, algebraMap_eq]]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.prod_mem _ fun j hj ↦ ?_)
    have hBj : B j ∈ W := by
      by_cases hjS : j ∈ S
      · exact hBW j hjS
      · exact absurd (hG_zero j hjS s hs) (Finsupp.mem_support_iff.mp hj)
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem lipLinF hBj)) _

private lemma weight_one_eq_degree {σ : Type*} (s : σ →₀ ℕ) :
    Finsupp.weight (1 : σ → ℕ) s = Finsupp.degree s := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]; rfl

private lemma homogeneousComponent_eq_self_of_isHomogeneous {σ : Type*}
    {p : MvPolynomial σ k} {n : ℕ} (hp : p.IsHomogeneous n) :
    p.homogeneousComponent n = p := by
  ext s; rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hne; exact h (weight_one_eq_degree s ▸ hp (Ne.symm hne))

private lemma homogeneousComponent_eq_zero_of_isHomogeneous {σ : Type*}
    {p : MvPolynomial σ k} {m n : ℕ} (hp : p.IsHomogeneous m) (hne : m ≠ n) :
    p.homogeneousComponent n = 0 := by
  ext s; rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with h
  · by_contra hc; exact hne ((hp hc).symm.trans (weight_one_eq_degree s ▸ h))
  · rfl

theorem tau_pos_of_isHomogeneous_pos {F : MvPolynomial (Fin 3) k} {m : ℕ}
    (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (hm : 1 ≤ m) : 1 ≤ tau F := by
  by_contra h0; push Not at h0
  have hbot : directrix F = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp h0)
  have hmem : F ∈ Algebra.adjoin k (lipLinF '' ((⊥ : Submodule k (Fin 3 → k)) : Set (Fin 3 → k))) :=
    (mem_adjoin_linForm_iff F ⊥).mpr hbot.le
  have hC : ∃ c : k, F = C c := by
    refine Algebra.adjoin_induction ?_ (fun c ↦ ⟨c, rfl⟩)
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [ha, hb, map_add]⟩)
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by rw [ha, hb, map_mul]⟩) hmem
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at hw
    exact ⟨0, by simp [hw, lipLinF]⟩
  obtain ⟨c, rfl⟩ := hC
  have hc : c ≠ 0 := fun h ↦ hF0 (by simp [h])
  have hdeg := hF (d := 0) (by simpa using hc)
  simp [Finsupp.weight_apply] at hdeg; omega

theorem exists_pow_of_tau_eq_one {F : MvPolynomial (Fin 3) k} {m : ℕ}
    (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (htau : tau F = 1) :
    ∃ (L : Fin 3 → k) (c : k), L ≠ 0 ∧ c ≠ 0 ∧
      directrix F = Submodule.span k {L} ∧ F = C c * (lipLinF L) ^ m := by
  have hfin : Module.finrank k (directrix F) = 1 := htau
  obtain ⟨⟨L, hLmem⟩, hLspan⟩ := finrank_eq_one_iff'.mp hfin
  have hL0 : L ≠ 0 := fun h ↦ hLspan.1 (Subtype.ext h)
  have hdir : directrix F = Submodule.span k {L} := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hLmem)
    obtain ⟨a, ha⟩ := hLspan.2 ⟨x, hx⟩
    exact Submodule.mem_span_singleton.mpr ⟨a, congrArg Subtype.val ha⟩
  have hmem : F ∈ Algebra.adjoin k (lipLinF '' (Submodule.span k {L} : Set (Fin 3 → k))) :=
    (mem_adjoin_linForm_iff F _).mpr hdir.le
  have hpoly : ∃ p : Polynomial k, F = Polynomial.aeval (lipLinF L) p := by
    refine Algebra.adjoin_induction ?_ (fun c ↦ ⟨Polynomial.C c, by simp⟩)
      (fun _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p + q, by rw [hp, hq, map_add]⟩)
      (fun _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p * q, by rw [hp, hq, map_mul]⟩) hmem
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨Polynomial.C a * Polynomial.X, ?_⟩
    simp [lipLinF, Finset.mul_sum, mul_assoc]
  obtain ⟨p, hp⟩ := hpoly
  have hcomp : F = C (p.coeff m) * (lipLinF L) ^ m := by
    have h1 : F.homogeneousComponent m = F := homogeneousComponent_eq_self_of_isHomogeneous hF
    conv_lhs => rw [← h1, hp, p.as_sum_range_C_mul_X_pow]
    rw [map_sum, map_sum]
    have hterm (j : ℕ) : (C (p.coeff j) * (lipLinF L) ^ j).IsHomogeneous j := by
      simpa [zero_add] using (isHomogeneous_C (Fin 3) (p.coeff j)).mul
        ((linForm_isHomogeneous L).pow j)
    by_cases hmlt : m < p.natDegree + 1
    · rw [Finset.sum_eq_single m (fun j _ hjm ↦ by
          simp only [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X]
          exact homogeneousComponent_eq_zero_of_isHomogeneous (hterm j) hjm)
        (fun h ↦ absurd (Finset.mem_range.mpr hmlt) h)]
      simp only [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X]
      exact homogeneousComponent_eq_self_of_isHomogeneous (hterm m)
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        simp only [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X]
        exact homogeneousComponent_eq_zero_of_isHomogeneous (hterm j)
          (by have := Finset.mem_range.mp hj; omega)]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  exact ⟨L, p.coeff m, hL0, fun hc ↦ hF0 (by rw [hcomp, hc, map_zero, zero_mul]), hdir, hcomp⟩

/-! ### 2. Arbitrary-Field Ridge Theorem in `ℙ²_k` -/

/-- Dehomogenization of `k[X₀, X₁, X₂]` on the affine chart `X₂ = 1` (`X₀ ↦ x, X₁ ↦ y, X₂ ↦ 1`). -/
@[expose] noncomputable def dehomog2 (k : Type*) [CommSemiring k] :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![X 0, X 1, 1]

/-- Homogenization of `f ∈ k[x, y]` of total degree `≤ m` into degree `m` in `k[X₀, X₁, X₂]`. -/
noncomputable def homog2 (m : ℕ) (f : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 3) k :=
  let _ := Classical.decEq (Fin 2 →₀ ℕ)
  ∑ s ∈ f.support,
    monomial (Finsupp.equivFunOnFinite.symm ![s 0, s 1, m - (s 0 + s 1)]) (f.coeff s)

private lemma weight_one_fin3' (s : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) s = s 0 + s 1 + s 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  simp [add_assoc]

private lemma dehomog2_totalDegree_le {F : MvPolynomial (Fin 3) k} {m : ℕ}
    (hF : F.IsHomogeneous m) : (dehomog2 k F).totalDegree ≤ m := by
  classical
  rw [F.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  have hdeg : s 0 + s 1 + s 2 = m := by rw [← weight_one_fin3']; exact hF (mem_support_iff.mp hs)
  rw [dehomog2, aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  have h0 : (X 0 ^ s 0 : MvPolynomial (Fin 2) k).totalDegree ≤ s 0 :=
    (totalDegree_pow (X 0 : MvPolynomial (Fin 2) k) (s 0)).trans (by simp)
  have h1 : (X 1 ^ s 1 : MvPolynomial (Fin 2) k).totalDegree ≤ s 1 :=
    (totalDegree_pow (X 1 : MvPolynomial (Fin 2) k) (s 1)).trans (by simp)
  omega

private lemma dehomog2_monomial (s : Fin 3 →₀ ℕ) (c : k) :
    dehomog2 k (monomial s c) =
      monomial (Finsupp.equivFunOnFinite.symm ![s 0, s 1]) c := by
  rw [dehomog2, aeval_monomial, algebraMap_eq, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp

private lemma coeff_dehomog2_of_isHomogeneous {F : MvPolynomial (Fin 3) k} {m : ℕ}
    (hF : F.IsHomogeneous m) (t : Fin 2 →₀ ℕ) :
    (dehomog2 k F).coeff t =
      if t 0 + t 1 ≤ m then
        F.coeff (Finsupp.equivFunOnFinite.symm ![t 0, t 1, m - (t 0 + t 1)])
      else 0 := by
  classical
  conv_lhs => rw [F.as_sum, map_sum, coeff_sum]
  simp_rw [dehomog2_monomial, coeff_monomial]
  have hproj (s : Fin 3 →₀ ℕ) (hs : s ∈ F.support) :
      ((Finsupp.equivFunOnFinite.symm ![s 0, s 1] : Fin 2 →₀ ℕ) = t) ↔
        t 0 + t 1 ≤ m ∧ s = Finsupp.equivFunOnFinite.symm ![t 0, t 1, m - (t 0 + t 1)] := by
    have hdeg : s 0 + s 1 + s 2 = m := by rw [← weight_one_fin3']; exact hF (mem_support_iff.mp hs)
    constructor
    · intro h
      have h0 : s 0 = t 0 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 : s 1 = t 1 := by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      refine ⟨by omega, ?_⟩
      ext i; fin_cases i <;> simp [h0, h1]; omega
    · rintro ⟨_, rfl⟩; ext i; fin_cases i <;> simp
  split_ifs with hle
  · let s₀ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![t 0, t 1, m - (t 0 + t 1)]
    by_cases hs₀ : s₀ ∈ F.support
    · rw [Finset.sum_eq_single s₀
        (fun s hs hne ↦ by
          split_ifs with h
          · exact absurd ((hproj s hs).mp h).2 hne
          · rfl)
        (fun h ↦ absurd hs₀ h)]
      split_ifs with h
      · rfl
      · exact absurd ((hproj s₀ hs₀).mpr ⟨hle, rfl⟩) h
    · rw [Finset.sum_eq_zero fun s hs ↦ by
        split_ifs with h
        · have hseq : s = s₀ := ((hproj s hs).mp h).2; rw [← hseq] at hs₀; exact absurd hs hs₀
        · rfl, notMem_support_iff.mp hs₀]
  · exact Finset.sum_eq_zero fun s hs ↦ by
      split_ifs with h
      · exact absurd ((hproj s hs).mp h).1 hle
      · rfl

private lemma homog2_dehomog2 {F : MvPolynomial (Fin 3) k} {m : ℕ} (hF : F.IsHomogeneous m) :
    homog2 m (dehomog2 k F) = F := by
  classical
  ext s; dsimp only [homog2]; rw [coeff_sum]; simp_rw [coeff_monomial]
  have hlift (t : Fin 2 →₀ ℕ) (ht : t ∈ (dehomog2 k F).support) :
      ((Finsupp.equivFunOnFinite.symm ![t 0, t 1, m - (t 0 + t 1)] : Fin 3 →₀ ℕ) = s) ↔
        s 0 + s 1 + s 2 = m ∧ t = Finsupp.equivFunOnFinite.symm ![s 0, s 1] := by
    have htle : t 0 + t 1 ≤ m := by
      by_contra hgt; apply mem_support_iff.mp ht
      rw [coeff_dehomog2_of_isHomogeneous hF]; simp [hgt]
    constructor
    · intro h
      have h0 : t 0 = s 0 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
      have h1 : t 1 = s 1 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
      have h2 : m - (t 0 + t 1) = s 2 := by simpa using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
      refine ⟨by omega, ?_⟩; ext i; fin_cases i <;> simp [h0, h1]
    · rintro ⟨hdeg, rfl⟩; ext i; fin_cases i <;> simp; omega
  by_cases hdeg : s 0 + s 1 + s 2 = m
  · let t₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![s 0, s 1]
    have ht₀_eq : (Finsupp.equivFunOnFinite.symm ![t₀ 0, t₀ 1, m - (t₀ 0 + t₀ 1)] :
        Fin 3 →₀ ℕ) = s := by ext i; fin_cases i <;> simp [t₀]; omega
    have ht₀_le : t₀ 0 + t₀ 1 ≤ m := by simp [t₀]; omega
    by_cases ht₀ : t₀ ∈ (dehomog2 k F).support
    · rw [Finset.sum_eq_single t₀
        (fun t ht hne ↦ by
          split_ifs with h
          · exact absurd ((hlift t ht).mp h).2 hne
          · rfl)
        (fun h ↦ absurd ht₀ h)]
      rw [show (if Finsupp.equivFunOnFinite.symm ![t₀ 0, t₀ 1, m - (t₀ 0 + t₀ 1)] = s then
            (dehomog2 k F).coeff t₀ else 0) = (dehomog2 k F).coeff t₀ by simp [ht₀_eq],
        coeff_dehomog2_of_isHomogeneous hF]
      simp [ht₀_le, ht₀_eq]
    · rw [Finset.sum_eq_zero fun t ht ↦ by
        split_ifs with h
        · have hteq : t = t₀ := ((hlift t ht).mp h).2; rw [← hteq] at ht₀; exact absurd ht ht₀
        · rfl]
      have h0 := notMem_support_iff.mp ht₀
      rw [coeff_dehomog2_of_isHomogeneous hF] at h0
      simp only [ht₀_le, ↓reduceIte, ht₀_eq] at h0
      exact h0.symm
  · have hFs0 : F.coeff s = 0 := by
      by_contra hne; exact hdeg (by rw [← weight_one_fin3']; exact hF hne)
    rw [hFs0]
    exact Finset.sum_eq_zero fun t ht ↦ by
      split_ifs with h
      · exact absurd ((hlift t ht).mp h).1 hdeg
      · rfl

private lemma totalDegree_mul_eq {σ : Type*} {p q : MvPolynomial σ k}
    (hp : p ≠ 0) (hq : q ≠ 0) : (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  refine le_antisymm (totalDegree_mul p q) ?_
  have htop_ne (r : MvPolynomial σ k) (hr : r ≠ 0) : r.homogeneousComponent r.totalDegree ≠ 0 := by
    obtain ⟨s, hs, hmax⟩ := r.support.exists_max_image (fun t ↦ t.sum fun _ n ↦ n)
      (MvPolynomial.support_nonempty.mpr hr)
    have hdeg : Finsupp.degree s = r.totalDegree :=
      le_antisymm (Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ n ↦ n) hs)
        (Finset.sup_le fun t ht ↦ hmax t ht)
    intro h0
    have hc := congrArg (fun g : MvPolynomial σ k ↦ g.coeff s) h0
    rw [coeff_homogeneousComponent] at hc; simp [hdeg, mem_support_iff.mp hs] at hc
  have hcomp_eq : (p * q).homogeneousComponent (p.totalDegree + q.totalDegree) =
      p.homogeneousComponent p.totalDegree * q.homogeneousComponent q.totalDegree := by
    set dp := p.totalDegree
    set dq := q.totalDegree
    have hp_sum : p = ∑ i ∈ Finset.range (dp + 1), p.homogeneousComponent i :=
      (sum_homogeneousComponent p).symm
    have hq_sum : q = ∑ j ∈ Finset.range (dq + 1), q.homogeneousComponent j :=
      (sum_homogeneousComponent q).symm
    conv_lhs => rw [hp_sum, hq_sum]
    rw [Finset.sum_mul_sum, map_sum]; simp_rw [map_sum]
    rw [Finset.sum_eq_single dp
        (fun i hi hne ↦ Finset.sum_eq_zero fun j hj ↦
          homogeneousComponent_eq_zero_of_isHomogeneous
            ((homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j q))
            (by have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega))
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
      Finset.sum_eq_single dq
        (fun j hj hne ↦ homogeneousComponent_eq_zero_of_isHomogeneous
          ((homogeneousComponent_isHomogeneous dp p).mul (homogeneousComponent_isHomogeneous j q))
          (by have := Finset.mem_range.mp hj; omega))
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)]
    exact homogeneousComponent_eq_self_of_isHomogeneous
      ((homogeneousComponent_isHomogeneous dp p).mul (homogeneousComponent_isHomogeneous dq q))
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr
    (hcomp_eq ▸ mul_ne_zero (htop_ne p hp) (htop_ne q hq))
  have hcs := mem_support_iff.mp hs; rw [coeff_homogeneousComponent] at hcs
  split_ifs at hcs with hsdeg
  · exact hsdeg ▸ Finset.le_sup (f := fun t : σ →₀ ℕ ↦ t.sum fun _ n ↦ n)
      (mem_support_iff.mpr hcs)
  · exact absurd rfl hcs

private lemma mem_pow_pred_of_mul_mem_span_pair_pow {R : Type*} [CommRing R] [IsDomain R]
    {a b g : R} (ha : a ≠ 0) (hb : ∀ r : R, a ∣ r * b → a ∣ r) {m : ℕ}
    (h : a * g ∈ Ideal.span {a, b} ^ (m + 1)) : g ∈ Ideal.span {a, b} ^ m := by
  have hsplit (n : ℕ) : Ideal.span ({a, b} : Set R) ^ (n + 1) ≤
      Ideal.span {a} * Ideal.span {a, b} ^ n ⊔ Ideal.span {b ^ (n + 1)} := by
    induction n with
    | zero =>
      simp only [zero_add, pow_zero, pow_one, mul_one]
      refine Ideal.span_le.mpr ?_; rintro x (rfl | rfl)
      · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
      · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
    | succ n ih =>
      rw [pow_succ]; refine (Ideal.mul_mono ih le_rfl).trans ?_; rw [Ideal.sup_mul]
      refine sup_le (by rw [mul_assoc, ← pow_succ]; exact le_sup_left) ?_
      rw [Ideal.span_mul_span]; refine Ideal.span_le.mpr ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [Set.mem_singleton_iff] at hx; subst hx
      rcases hy with hy | hy
      · dsimp only; rw [hy, mul_comm (b ^ (n + 1)) a]
        exact Ideal.mem_sup_left (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton a))
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp : b ∈ ({a, b} : Set R))) _))
      · dsimp only; rw [hy]
        exact Ideal.mem_sup_right (by rw [pow_succ]; exact Ideal.subset_span rfl)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsplit m h)
  obtain ⟨h₁, hh₁, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
  have hdvd_pow (n : ℕ) : a ∣ r * b ^ n → a ∣ r := by
    induction n with
    | zero => simp
    | succ n ihn => intro hn; exact ihn (hb (r * b ^ n) (by simpa [pow_succ, mul_assoc] using hn))
  obtain ⟨r', rfl⟩ := hdvd_pow (m + 1) ⟨g - h₁, by linear_combination huv⟩
  have hcancel : a * (g - (h₁ + r' * b ^ (m + 1))) = 0 := by linear_combination -huv
  have heq : g = h₁ + r' * b ^ (m + 1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left ha)
  rw [heq]
  exact add_mem hh₁ (Ideal.mul_mem_left _ r'
    (Ideal.pow_le_pow_right (Nat.le_succ m)
      (Ideal.pow_mem_pow (Ideal.subset_span (by simp : b ∈ ({a, b} : Set R))) _)))

/-- The `k`-algebra isomorphism `k[x, y] ≃ₐ[k] k[x][y]` sending `X 0 ↦ C X`, `X 1 ↦ X`. -/
private noncomputable def eXY :
    MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
  AlgEquiv.ofAlgHom
    (aeval ![Polynomial.C Polynomial.X, Polynomial.X])
    (Polynomial.eval₂AlgHom (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)) (X 1)
      fun _ ↦ Commute.all _ _)
    (by
      apply Polynomial.algHom_ext'
      · apply Polynomial.algHom_ext; simp
      · simp)
    (by ext i; fin_cases i <;> simp)

private lemma poly_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma eXY_symm_C (p : Polynomial k) :
    (eXY (k := k)).symm (Polynomial.C p) = Polynomial.aeval (X 0) p := by
  simp [eXY]

private lemma eXY_symm_X : (eXY (k := k)).symm Polynomial.X = X 1 := by simp [eXY]

private lemma totalDegree_eXY_symm_le (q : Polynomial (Polynomial k)) :
    ((eXY (k := k)).symm q).totalDegree ≤
      q.support.sup fun j ↦ (q.coeff j).natDegree + j := by
  classical
  have h1 : ∀ j, ((eXY (k := k)).symm (Polynomial.C (q.coeff j) * Polynomial.X ^ j)).totalDegree ≤
      (q.coeff j).natDegree + j := fun j ↦ by
    have hC (p : Polynomial k) :
        ((eXY (k := k)).symm (Polynomial.C p)).totalDegree ≤ p.natDegree := by
      rw [eXY_symm_C]
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
      rw [map_sum]
      refine totalDegree_finsetSum_le fun i hi ↦ ?_
      have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X]
      exact (totalDegree_mul _ _).trans (by
        simp only [totalDegree_C, zero_add]
        exact (totalDegree_pow _ _).trans (by simp [hi']))
    rw [map_mul, map_pow, eXY_symm_X]
    exact (totalDegree_mul _ _).trans (add_le_add (hC _) ((totalDegree_pow _ _).trans (by simp)))
  conv_lhs => rw [q.as_sum_support_C_mul_X_pow, map_sum]
  exact totalDegree_finsetSum_le fun j hj ↦
    (h1 j).trans (Finset.le_sup (f := fun j ↦ (q.coeff j).natDegree + j) hj)

private lemma eXY_monomial_coeff (s : Fin 2 →₀ ℕ) (c : k) (j : ℕ) :
    (eXY (k := k) (monomial s c)).coeff j =
      if s 1 = j then Polynomial.C c * Polynomial.X ^ (s 0) else 0 := by
  rw [eXY, AlgEquiv.ofAlgHom_apply, aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (algebraMap k (Polynomial (Polynomial k))) c *
      (Polynomial.C Polynomial.X ^ s 0 * Polynomial.X ^ s 1) =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ s 0) * Polynomial.X ^ s 1 := by
    have hc : (algebraMap k (Polynomial (Polynomial k))) c = Polynomial.C (Polynomial.C c) := rfl
    rw [hc, map_mul, map_pow, mul_assoc]
  rw [h1, Polynomial.coeff_C_mul_X_pow]
  by_cases h : s 1 = j
  · simp [h]
  · simp [h, Ne.symm h]

private lemma eXY_coeff_deg_le (h : MvPolynomial (Fin 2) k) (j : ℕ) :
    ((eXY (k := k) h).coeff j).natDegree + j ≤ h.totalDegree ∨ (eXY (k := k) h).coeff j = 0 := by
  classical
  by_cases hj0 : (eXY (k := k) h).coeff j = 0
  · exact Or.inr hj0
  · left
    have hcoeff_eq : (eXY (k := k) h).coeff j =
        ∑ s ∈ h.support, (eXY (k := k) (monomial s (h.coeff s))).coeff j := by
      conv_lhs => rw [h.as_sum, map_sum]
      exact poly_sum_coeff _ _ _
    have hle : ((eXY (k := k) h).coeff j).natDegree ≤
        h.support.sup fun s ↦ if s 1 = j then s 0 else 0 := by
      rw [hcoeff_eq]
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
      change ((eXY (k := k) (monomial s (h.coeff s))).coeff j).natDegree ≤ _
      rw [eXY_monomial_coeff]; split_ifs with h1
      · exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)).trans
          (by
            simpa [h1] using Finset.le_sup
              (f := fun t : Fin 2 →₀ ℕ ↦ if t 1 = j then t 0 else 0) hs)
      · simp
    have hne : ∃ s ∈ h.support, s 1 = j := by
      by_contra hall; push Not at hall
      apply hj0; rw [hcoeff_eq]
      exact Finset.sum_eq_zero fun s hs ↦ by
        rw [eXY_monomial_coeff]; split_ifs with h1
        · exact absurd h1 (hall s hs)
        · rfl
    obtain ⟨s₁, hs₁, hs₁j⟩ := hne
    have hdeg_s (s : Fin 2 →₀ ℕ) (hs : s ∈ h.support) : s 0 + s 1 ≤ h.totalDegree := by
      have := Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t.sum fun _ n ↦ n) hs
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
    have hjle : j ≤ h.totalDegree := by have := hdeg_s s₁ hs₁; omega
    have hsup : h.support.sup (fun s ↦ if s 1 = j then s 0 else 0) ≤ h.totalDegree - j :=
      Finset.sup_le fun s hs ↦ by
        split_ifs with h1
        · have := hdeg_s s hs; omega
        · omega
    omega

private lemma eXY_natDegree_le (h : MvPolynomial (Fin 2) k) :
    (eXY (k := k) h).natDegree ≤ h.totalDegree := by
  by_cases h0 : eXY (k := k) h = 0
  · simp [h0]
  · rcases eXY_coeff_deg_le h (eXY (k := k) h).natDegree with hle | hzero
    · omega
    · exact absurd hzero (Polynomial.leadingCoeff_ne_zero.mpr h0)

private lemma eq_C_mul_pow_of_step {a b : MvPolynomial (Fin 2) k}
    (ha : a ≠ 0) (ha_deg : 1 ≤ a.totalDegree) (hreg : ∀ r, a ∣ r * b → a ∣ r)
    (hstep : ∀ n ≥ 1, ∀ h ∈ Ideal.span {a, b} ^ n, h.totalDegree ≤ n → a ∣ h) :
    ∀ n, ∀ h ∈ Ideal.span {a, b} ^ n, h.totalDegree ≤ n → ∃ c : k, h = C c * a ^ n := by
  intro n; induction n with
  | zero =>
    intro h _ hdeg; refine ⟨h.coeff 0, ?_⟩; ext s; rw [pow_zero, mul_one, coeff_C]
    by_cases hs : s = 0
    · simp [hs]
    · simp only [Ne.symm hs, ↓reduceIte]
      by_contra hne
      have hle : s 0 + s 1 ≤ h.totalDegree := by
        have := Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t.sum fun _ n ↦ n)
          (mem_support_iff.mpr hne)
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
      have h00 : s 0 = 0 ∧ s 1 = 0 := by omega
      exact hs (by ext i; fin_cases i <;> simp [h00.1, h00.2])
  | succ n ihn =>
    intro h hh hdeg
    obtain ⟨h₁, rfl⟩ := hstep (n + 1) (Nat.succ_pos n) h hh hdeg
    by_cases h10 : h₁ = 0
    · exact ⟨0, by simp [h10]⟩
    · have hh₁_mem := mem_pow_pred_of_mul_mem_span_pair_pow ha hreg hh
      have hh₁_deg : h₁.totalDegree ≤ n := by
        have := totalDegree_mul_eq ha h10; omega
      obtain ⟨c, rfl⟩ := ihn h₁ hh₁_mem hh₁_deg
      exact ⟨c, by ring⟩

/-- **Arbitrary-Field Ridge Theorem on the affine chart `X₂ = 1` of `ℙ²_k`**:
For ANY field `k` (including imperfect fields of characteristic `p > 0`), ANY nonzero homogeneous
form `F ∈ k[X₀, X₁, X₂]` of degree `m ≥ 1`, and ANY maximal ideal `𝔪 ⊂ k[x, y]` such that
`dehomog2 k F ∈ 𝔪 ^ m`, every linear form in `directrix F` vanishes at `𝔪`. -/
theorem ridge_theorem_affine {F : MvPolynomial (Fin 3) k} {m : ℕ}
    (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (hm : 1 ≤ m)
    (𝔪 : Ideal (MvPolynomial (Fin 2) k)) [𝔪.IsMaximal]
    (hmem : dehomog2 k F ∈ 𝔪 ^ m) :
    ∀ L ∈ directrix F, dehomog2 k (lipLinF L) ∈ 𝔪 := by
  classical
  let W : Submodule k (Fin 3 → k) :=
    { carrier := {L | dehomog2 k (lipLinF L) ∈ 𝔪}
      zero_mem' := by simp [lipLinF]
      add_mem' := fun {a b} ha hb ↦ by
        simpa [lipLinF, map_add, add_mul, Finset.sum_add_distrib] using add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        change dehomog2 k (lipLinF (c • a)) ∈ 𝔪
        rw [show dehomog2 k (lipLinF (c • a)) = C c * dehomog2 k (lipLinF a) by
          simp [lipLinF, Finset.mul_sum, mul_assoc]]
        exact Ideal.mul_mem_left _ _ ha }
  suffices hle : directrix F ≤ W from hle
  rw [← mem_adjoin_linForm_iff]
  have hf_deg : (dehomog2 k F).totalDegree ≤ m := dehomog2_totalDegree_le hF
  have hf0 : dehomog2 k F ≠ 0 := fun h0 ↦ hF0 (by rw [← homog2_dehomog2 hF, h0]; simp [homog2])
  let _ : Field (MvPolynomial (Fin 2) k ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let α : MvPolynomial (Fin 2) k ⧸ 𝔪 := Ideal.Quotient.mk 𝔪 (X 0)
  have hint : _root_.IsIntegral k α :=
    MvPolynomial.quotient_mk_comp_C_isIntegral_of_isJacobsonRing 𝔪 α
  let P : Polynomial k := minpoly k α
  have hP_mon : P.Monic := minpoly.monic hint
  have hP_irr : Irreducible P := minpoly.irreducible hint
  have hP_pos : 1 ≤ P.natDegree := minpoly.natDegree_pos hint
  let aP : MvPolynomial (Fin 2) k := (eXY (k := k)).symm (Polynomial.C P)
  have haP_mem : aP ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.mp <| by
    have hcomp : (Ideal.Quotient.mk 𝔪).comp ((eXY (k := k)).symm.toRingHom.comp Polynomial.C) =
        (Polynomial.aeval α).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro c
        change Ideal.Quotient.mk 𝔪 ((eXY (k := k)).symm (Polynomial.C (Polynomial.C c))) =
          Polynomial.aeval α (Polynomial.C c)
        rw [eXY_symm_C, Polynomial.aeval_C, Polynomial.aeval_C, algebraMap_eq]; rfl
      · simp [eXY, α]
    exact (RingHom.congr_fun hcomp P).trans (minpoly.aeval k α)
  have haP_deg : aP.totalDegree = P.natDegree := by
    refine le_antisymm ((totalDegree_eXY_symm_le (Polynomial.C P)).trans ?_) ?_
    · refine Finset.sup_le fun j hj ↦ ?_
      have hj0 : j = 0 := by
        by_contra hne; exact Polynomial.mem_support_iff.mp hj (by simp [Polynomial.coeff_C, hne])
      simp [hj0]
    · rcases eXY_coeff_deg_le aP 0 with hle | h0
      · simpa [aP] using hle
      · simp [aP, hP_mon.ne_zero] at h0
  have _ : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP_irr
  let K₁ := Polynomial k ⧸ Ideal.span {P}
  let _ : Field K₁ := Ideal.Quotient.field (Ideal.span {P})
  let π : MvPolynomial (Fin 2) k →+* Polynomial K₁ :=
    (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {P}))).comp (eXY (k := k)).toRingHom
  have hπ_surj : Function.Surjective π :=
    (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp (eXY (k := k)).surjective
  have hπ_ker (g : MvPolynomial (Fin 2) k) : π g = 0 ↔ aP ∣ g := by
    constructor
    · intro h0
      have hdiv : ∀ j, P ∣ (eXY (k := k) g).coeff j := fun j ↦
        Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq_zero_iff_mem.mp <| by
          simpa [π, Polynomial.coeff_map] using congrArg (fun p : Polynomial K₁ ↦ p.coeff j) h0
      let q : Polynomial (Polynomial k) :=
        ∑ j ∈ (eXY (k := k) g).support, Polynomial.C (Classical.choose (hdiv j)) * Polynomial.X ^ j
      refine ⟨(eXY (k := k)).symm q, (eXY (k := k)).injective ?_⟩
      rw [map_mul, (eXY (k := k)).apply_symm_apply, (eXY (k := k)).apply_symm_apply]
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_); rw [Polynomial.coeff_C_mul]
      dsimp only [q]; rw [poly_sum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j ∈ (eXY (k := k) g).support
      · rw [Finset.sum_eq_single j
          (fun i _ hne ↦ by split_ifs with h; exacts [absurd h.symm hne, rfl])
          (fun h ↦ absurd hj h)]
        simp only [↓reduceIte]; exact Classical.choose_spec (hdiv j)
      · rw [Finset.sum_eq_zero fun i hi ↦ by
            split_ifs with h
            · exact absurd (h ▸ hi) hj
            · rfl,
          mul_zero, Polynomial.notMem_support_iff.mp hj]
    · rintro ⟨q, rfl⟩
      have hπaP : π aP = 0 := by
        ext j; rw [Polynomial.coeff_zero]
        have hmap : (π aP).coeff j =
            Ideal.Quotient.mk (Ideal.span {P}) ((eXY (k := k) aP).coeff j) := by
          simp [π, Polynomial.coeff_map]
        rw [hmap, show eXY (k := k) aP = Polynomial.C P from (eXY (k := k)).apply_symm_apply _,
          Polynomial.coeff_C]
        split_ifs
        · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        · exact map_zero _
      rw [map_mul, hπaP, zero_mul]
  let J : Ideal (Polynomial K₁) := 𝔪.map π
  have hJ_max : J.IsMaximal := by
    have hker_le : RingHom.ker π ≤ 𝔪 := fun g hg ↦ by
      obtain ⟨q, rfl⟩ := (hπ_ker g).mp hg; exact Ideal.mul_mem_right q 𝔪 haP_mem
    have htop : J ≠ ⊤ := fun htop ↦ by
      obtain ⟨g, hg, hg1⟩ := (Ideal.mem_map_iff_of_surjective π hπ_surj).mp
        ((Ideal.eq_top_iff_one J).mp htop)
      have h1 : g - 1 ∈ 𝔪 := hker_le (by simp [RingHom.mem_ker, hg1])
      exact ‹𝔪.IsMaximal›.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr (by simpa using sub_mem hg h1))
    refine ⟨htop, fun K hJK ↦ ?_⟩
    have hcomap_gt : 𝔪 < K.comap π := lt_of_le_of_ne
      (fun g hg ↦ hJK.le (Ideal.mem_map_of_mem π hg)) fun heq ↦ by
        obtain ⟨y, hyK, hyJ⟩ := IsConcreteLE.exists_of_lt hJK
        obtain ⟨g, rfl⟩ := hπ_surj y
        exact hyJ (Ideal.mem_map_of_mem π (heq ▸ hyK))
    have hcomap_top : K.comap π = ⊤ := by
      by_contra hne; exact hcomap_gt.ne (‹𝔪.IsMaximal›.eq_of_le hne hcomap_gt.le)
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : MvPolynomial (Fin 2) k) ∈ K.comap π := hcomap_top ▸ Submodule.mem_top
    simpa using h1
  obtain ⟨Q₀, hQ₀⟩ := IsPrincipalIdealRing.principal J
  have hQ₀_ne : Q₀ ≠ 0 := fun h0 ↦ by
    have hbot : J = ⊥ := by rw [hQ₀, h0]; simp
    have hX_gt : J < Ideal.span ({Polynomial.X} : Set (Polynomial K₁)) := by
      rw [hbot]; exact bot_lt_iff_ne_bot.mpr (by simp [Polynomial.X_ne_zero])
    have hX_top : Ideal.span ({Polynomial.X} : Set (Polynomial K₁)) = ⊤ := by
      by_contra hne; exact hX_gt.ne (hJ_max.eq_of_le hne hX_gt.le)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp hX_top)
    have h01 := congrArg (Polynomial.eval (0 : K₁)) hr
    simp at h01
  let Qb : Polynomial K₁ := Polynomial.C Q₀.leadingCoeff⁻¹ * Q₀
  have hQb_mon : Qb.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne)]
  have hJ_eq : J = Ideal.span {Qb} := by
    rw [hQ₀]; refine le_antisymm ?_ ?_ <;> rw [Ideal.span_singleton_le_span_singleton]
    · refine ⟨Polynomial.C Q₀.leadingCoeff, ?_⟩
      dsimp only [Qb]
      rw [mul_comm, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne), map_one, one_mul]
    · exact ⟨Polynomial.C Q₀.leadingCoeff⁻¹, mul_comm _ _⟩
  have hQb_pos : 1 ≤ Qb.natDegree := by
    by_contra hlt
    have h0 : Qb.natDegree = 0 := by omega
    have h1 : Qb = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQb_mon h0
    exact hJ_max.ne_top (by rw [hJ_eq, h1]; exact Ideal.span_singleton_one)
  obtain ⟨bQ, hbQ_mem, hbQ_π⟩ : ∃ bQ ∈ 𝔪, π bQ = Qb := by
    have hmemJ : Qb ∈ 𝔪.map π := by change Qb ∈ J; rw [hJ_eq]; exact Ideal.subset_span rfl
    exact (Ideal.mem_map_iff_of_surjective π hπ_surj).mp hmemJ
  have h𝔪_eq : 𝔪 = Ideal.span {aP, bQ} := by
    refine le_antisymm (fun g hg ↦ ?_) (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption))
    have hπg : Qb ∣ π g := Ideal.mem_span_singleton.mp (hJ_eq ▸ Ideal.mem_map_of_mem π hg)
    obtain ⟨rb, hrb⟩ := hπg
    obtain ⟨r, rfl⟩ := hπ_surj rb
    have hker : π (g - bQ * r) = 0 := by rw [map_sub, map_mul, hbQ_π, hrb, sub_self]
    obtain ⟨q, hq⟩ := (hπ_ker _).mp hker
    have : g = aP * q + bQ * r := by linear_combination hq
    rw [this]; exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have hfinish (L : Fin 3 → k) (hLW : L ∈ W) (c : k)
      (heq : dehomog2 k F = C c * (dehomog2 k (lipLinF L)) ^ m) :
      F ∈ Algebra.adjoin k (lipLinF '' (W : Set (Fin 3 → k))) := by
    have hhom : (C c * (lipLinF L) ^ m).IsHomogeneous m := by
      simpa [zero_add] using (isHomogeneous_C (Fin 3) c).mul ((linForm_isHomogeneous L).pow m)
    have hFeq : F = C c * (lipLinF L) ^ m := by
      rw [← homog2_dehomog2 hF, ← homog2_dehomog2 hhom, heq, map_mul, map_pow]; simp [dehomog2]
    rw [hFeq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem lipLinF hLW)) _)
  by_cases hQ2 : 2 ≤ Qb.natDegree
  · have haP_ne : aP ≠ 0 := fun h0 ↦ hP_mon.ne_zero <| by
      have := congrArg (eXY (k := k)) h0; simpa [aP] using this
    have hreg : ∀ r, aP ∣ r * bQ → aP ∣ r := fun r hr ↦ (hπ_ker r).mp <| by
      have h0 := (hπ_ker _).mpr hr; rw [map_mul, hbQ_π] at h0
      exact (mul_eq_zero.mp h0).resolve_right hQb_mon.ne_zero
    have hstep : ∀ n ≥ 1, ∀ h ∈ Ideal.span {aP, bQ} ^ n, h.totalDegree ≤ n → aP ∣ h :=
      fun n hn h hh hdeg ↦ (hπ_ker h).mp <| by
        by_contra hne
        have hmem_pow : π h ∈ Ideal.span {Qb} ^ n := by
          have := Ideal.mem_map_of_mem π (h𝔪_eq ▸ hh)
          rw [Ideal.map_pow] at this; rwa [← hJ_eq]
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem_pow
        have hdvd := Polynomial.natDegree_le_of_dvd hmem_pow hne
        rw [Polynomial.natDegree_pow] at hdvd
        have hπdeg : (π h).natDegree ≤ n :=
          Polynomial.natDegree_map_le.trans ((eXY_natDegree_le h).trans hdeg)
        nlinarith
    obtain ⟨c, hc⟩ := eq_C_mul_pow_of_step haP_ne (haP_deg ▸ hP_pos) hreg hstep m
      (dehomog2 k F) (h𝔪_eq ▸ hmem) hf_deg
    have hc0 : c ≠ 0 := fun h0 ↦ hf0 (by simp [hc, h0])
    by_cases hP2 : 2 ≤ P.natDegree
    · exfalso
      have hpow_deg : ∀ n : ℕ, (aP ^ n).totalDegree = n * aP.totalDegree := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ihn => rw [pow_succ, totalDegree_mul_eq (pow_ne_zero n haP_ne) haP_ne, ihn]; ring
      have hdeg_pow : (C c * aP ^ m).totalDegree = m * aP.totalDegree := by
        rw [totalDegree_mul_eq (by simpa using hc0) (pow_ne_zero m haP_ne), totalDegree_C,
          zero_add, hpow_deg]
      rw [hc, hdeg_pow, haP_deg] at hf_deg; nlinarith
    · have hP1 : P.natDegree = 1 := by omega
      let a₀ : k := -(P.coeff 0)
      have hP_eq : P = Polynomial.X - Polynomial.C a₀ := by
        ext i; match i with
        | 0 => simp [a₀]
        | 1 => simpa [hP1] using hP_mon.coeff_natDegree
        | i + 2 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]; simp
      have haP_eq : aP = dehomog2 k (lipLinF ![1, 0, -a₀]) := by
        simp [aP, hP_eq, eXY_symm_C, lipLinF, Fin.sum_univ_three, dehomog2, sub_eq_add_neg]
      exact hfinish ![1, 0, -a₀] (show dehomog2 k (lipLinF ![1, 0, -a₀]) ∈ 𝔪 from haP_eq ▸ haP_mem)
        c (haP_eq ▸ hc)
  · have hQ1 : Qb.natDegree = 1 := by omega
    let rb : K₁ := -(Qb.coeff 0)
    have hQb_eq : Qb = Polynomial.X - Polynomial.C rb := by
      ext i; match i with
      | 0 => simp [rb]
      | 1 => simpa [hQ1] using hQb_mon.coeff_natDegree
      | i + 2 =>
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]; simp
    obtain ⟨R₀, hR₀⟩ := Ideal.Quotient.mk_surjective rb
    let R : Polynomial k := R₀ %ₘ P
    have hR_mk : Ideal.Quotient.mk (Ideal.span {P}) R = rb := by
      rw [← hR₀, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-(R₀ /ₘ P), by linear_combination Polynomial.modByMonic_add_div R₀ P⟩
    have hR_lt : R.natDegree < P.natDegree := by
      by_cases hR0 : R = 0
      · simp [hR0]; omega
      · exact Polynomial.natDegree_modByMonic_lt R₀ hP_mon fun h1 ↦ by
          rw [h1, Polynomial.natDegree_one] at hP_pos; omega
    let aR : MvPolynomial (Fin 2) k := (eXY (k := k)).symm (Polynomial.X - Polynomial.C R)
    have hπ_aR : π aR = Qb := by
      rw [hQb_eq]; simp [π, aR, hR_mk]
    have haR_mem : aR ∈ 𝔪 := by
      have h0 : π (aR - bQ) = 0 := by rw [map_sub, hπ_aR, hbQ_π, sub_self]
      obtain ⟨q, hq⟩ := (hπ_ker _).mp h0
      have : aR = bQ + aP * q := by linear_combination hq
      rw [this]; exact add_mem hbQ_mem (Ideal.mul_mem_right _ _ haP_mem)
    have h𝔪_eqR : 𝔪 = Ideal.span {aR, aP} := by
      rw [h𝔪_eq]; refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro x (hx | hx)
        · rw [hx]; exact Ideal.subset_span (by simp)
        · rw [hx]
          have h0 : π (bQ - aR) = 0 := by rw [map_sub, hbQ_π, hπ_aR, sub_self]
          obtain ⟨q, hq⟩ := (hπ_ker _).mp h0
          rw [show bQ = aR + aP * q by linear_combination hq]
          exact add_mem (Ideal.subset_span (by simp))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      · rintro x (hx | hx)
        · rw [hx]; exact h𝔪_eq ▸ haR_mem
        · rw [hx]; exact Ideal.subset_span (by simp)
    by_cases hP2 : 2 ≤ P.natDegree
    · let ψ : MvPolynomial (Fin 2) k →+* Polynomial k :=
        (Polynomial.evalRingHom R).comp (eXY (k := k)).toRingHom
      have hψ_ker (g : MvPolynomial (Fin 2) k) : ψ g = 0 ↔ aR ∣ g := by
        change Polynomial.IsRoot (eXY (k := k) g) R ↔ aR ∣ g
        rw [← Polynomial.dvd_iff_isRoot]
        exact ⟨fun ⟨q, hq⟩ ↦ ⟨eXY.symm q, eXY.injective (by simp [aR, hq])⟩,
          fun ⟨q, hq⟩ ↦ ⟨eXY q, by have := congrArg (eXY (k := k)) hq; simpa [aR] using this⟩⟩
      have haR_ne : aR ≠ 0 := fun h0 ↦ by
        have := congrArg (fun p : Polynomial (Polynomial k) ↦ p.coeff 1)
          (congrArg (eXY (k := k)) h0)
        simp [aR] at this
      have haR_deg : max 1 R.natDegree ≤ aR.totalDegree := by
        refine max_le ?_ ?_
        · rcases eXY_coeff_deg_le aR 1 with hle | h0
          · omega
          · simp [aR] at h0
        · by_cases hR0 : R = 0
          · simp [hR0]
          · rcases eXY_coeff_deg_le aR 0 with hle | h0
            · simpa [aR] using hle
            · simp [aR, hR0] at h0
      have hreg : ∀ r, aR ∣ r * aP → aR ∣ r := fun r hr ↦ (hψ_ker r).mp <| by
        have h0 := (hψ_ker _).mpr hr
        rw [map_mul, show ψ aP = P by simp [ψ, aP]] at h0
        exact (mul_eq_zero.mp h0).resolve_right hP_mon.ne_zero
      have hstep : ∀ n ≥ 1, ∀ h ∈ Ideal.span {aR, aP} ^ n, h.totalDegree ≤ n → aR ∣ h :=
        fun n hn h hh hdeg ↦ (hψ_ker h).mp <| by
          by_contra hne
          have hmem_pow : ψ h ∈ Ideal.span {P} ^ n := by
            have h1 := Ideal.mem_map_of_mem ψ hh
            rw [Ideal.map_pow, Ideal.map_span] at h1
            have hset : ψ '' {aR, aP} = {0, P} := by
              ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨_, rfl | rfl, rfl⟩
                · left; simp [ψ, aR]
                · right; simp [ψ, aP]
              · rintro (rfl | rfl)
                · exact ⟨aR, Or.inl rfl, by simp [ψ, aR]⟩
                · exact ⟨aP, Or.inr rfl, by simp [ψ, aP]⟩
            rw [hset] at h1
            have h0P : Ideal.span ({0, P} : Set (Polynomial k)) = Ideal.span {P} := by simp
            rwa [h0P] at h1
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem_pow
          have hdvd := Polynomial.natDegree_le_of_dvd hmem_pow hne
          rw [Polynomial.natDegree_pow] at hdvd
          have hψdeg : (ψ h).natDegree ≤ n * (P.natDegree - 1) := by
            change (Polynomial.eval R (eXY (k := k) h)).natDegree ≤ _
            rw [Polynomial.eval_eq_sum]
            refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
            have hcj : ((eXY (k := k) h).coeff j).natDegree + j ≤ n := by
              rcases eXY_coeff_deg_le h j with hle | h0
              · exact hle.trans hdeg
              · exact absurd h0 (Polynomial.mem_support_iff.mp hj)
            refine (Polynomial.natDegree_mul_le).trans ?_
            have hRp : (R ^ j).natDegree ≤ j * (P.natDegree - 1) :=
              (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left j (by omega))
            have h1le : 1 ≤ P.natDegree - 1 := by omega
            nlinarith
          have hPsub : P.natDegree - 1 + 1 = P.natDegree := by omega
          nlinarith
      obtain ⟨c, hc⟩ := eq_C_mul_pow_of_step haR_ne ((le_max_left _ _).trans haR_deg) hreg hstep m
        (dehomog2 k F) (h𝔪_eqR ▸ hmem) hf_deg
      have hc0 : c ≠ 0 := fun h0 ↦ hf0 (by simp [hc, h0])
      by_cases hR2 : 2 ≤ R.natDegree
      · exfalso
        have hpow_deg : ∀ n : ℕ, (aR ^ n).totalDegree = n * aR.totalDegree := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ihn => rw [pow_succ, totalDegree_mul_eq (pow_ne_zero n haR_ne) haR_ne, ihn]; ring
        have hdeg_pow : (C c * aR ^ m).totalDegree = m * aR.totalDegree := by
          rw [totalDegree_mul_eq (by simpa using hc0) (pow_ne_zero m haR_ne), totalDegree_C,
            zero_add, hpow_deg]
        rw [hc, hdeg_pow] at hf_deg
        have : 2 ≤ aR.totalDegree := hR2.trans ((le_max_right _ _).trans haR_deg)
        nlinarith
      · have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
          ext i; match i with
          | 0 => simp
          | 1 => simp
          | i + 2 =>
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add,
              Polynomial.coeff_C, Polynomial.coeff_C_mul_X]; simp
        have haR_eq : aR = dehomog2 k (lipLinF ![-(R.coeff 1), 1, -(R.coeff 0)]) := by
          have haR_val : aR = X 1 - (C (R.coeff 0) + C (R.coeff 1) * X 0) := by
            dsimp only [aR]; rw [map_sub, eXY_symm_X, eXY_symm_C]
            conv_lhs => rw [hR_eq]
            simp [Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
          rw [haR_val]
          simp only [lipLinF, Fin.sum_univ_three, dehomog2, map_add, map_mul, aeval_C,
            algebraMap_eq, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            mul_one, map_neg, map_one]
          ring
        exact hfinish ![-(R.coeff 1), 1, -(R.coeff 0)]
          (show dehomog2 k (lipLinF ![-(R.coeff 1), 1, -(R.coeff 0)]) ∈ 𝔪 from haR_eq ▸ haR_mem)
          c (haR_eq ▸ hc)
    · have hP1 : P.natDegree = 1 := by omega
      let a₀ : k := -(P.coeff 0)
      have hP_eq : P = Polynomial.X - Polynomial.C a₀ := by
        ext i; match i with
        | 0 => simp [a₀]
        | 1 => simpa [hP1] using hP_mon.coeff_natDegree
        | i + 2 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]; simp
      have hR0 : R.natDegree = 0 := by omega
      let b₀ : k := R.coeff 0
      have hR_eq : R = Polynomial.C b₀ := by
        ext i; match i with
        | 0 => simp [b₀]
        | i + 1 =>
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_C]; simp
      have haP_eq : aP = X 0 - C a₀ := by simp [aP, hP_eq, eXY_symm_C]
      have haR_eq : aR = X 1 - C b₀ := by simp [aR, hR_eq, eXY_symm_X, eXY_symm_C]
      let g : MvPolynomial (Fin 2) k := aeval ![X 0 + C a₀, X 1 + C b₀] (dehomog2 k F)
      have hg_mem : g ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) k)) ^ m := by
        have hmem' : dehomog2 k F ∈ Ideal.span ({X 1 - C b₀, X 0 - C a₀} :
            Set (MvPolynomial (Fin 2) k)) ^ m := by
          rwa [h𝔪_eqR, haR_eq, haP_eq] at hmem
        let τ : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
          (aeval ![X 0 + C a₀, X 1 + C b₀]).toRingHom
        have hmap : τ (dehomog2 k F) ∈ Ideal.span (τ '' {X 1 - C b₀, X 0 - C a₀}) ^ m := by
          have h := Ideal.mem_map_of_mem τ hmem'; rwa [Ideal.map_pow, Ideal.map_span] at h
        have hset : τ '' {X 1 - C b₀, X 0 - C a₀} =
            ({X 0, X 1} : Set (MvPolynomial (Fin 2) k)) := by
          ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨by rintro ⟨_, rfl | rfl, rfl⟩ <;> simp [τ],
            by rintro (rfl | rfl); exacts [⟨X 0 - C a₀, Or.inr rfl, by simp [τ]⟩,
              ⟨X 1 - C b₀, Or.inl rfl, by simp [τ]⟩]⟩
        rw [hset] at hmap; exact hmap
      have hg_deg : g.totalDegree ≤ m := by
        dsimp only [g]; rw [(dehomog2 k F).as_sum, map_sum]
        refine totalDegree_finsetSum_le fun s hs ↦ ?_
        have hsle : s 0 + s 1 ≤ m := by
          have := Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t.sum fun _ n ↦ n) hs
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
          exact this.trans hf_deg
        rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hlin (i : Fin 2) (c : k) : (X i + C c : MvPolynomial (Fin 2) k).totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le (by simp) (by simp))
        have h0 : ((X 0 + C a₀ : MvPolynomial (Fin 2) k) ^ s 0).totalDegree ≤ s 0 :=
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s 0) (hlin 0 a₀))
        have h1 : ((X 1 + C b₀ : MvPolynomial (Fin 2) k) ^ s 1).totalDegree ≤ s 1 :=
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s 1) (hlin 1 b₀))
        refine (totalDegree_mul _ _).trans ?_; simp only [totalDegree_C, zero_add]
        exact (totalDegree_mul _ _).trans (by omega)
      have hg_hom : g.IsHomogeneous m := by
        intro s hs
        have hle : s 0 + s 1 ≤ m := by
          have := Finset.le_sup (f := fun t : Fin 2 →₀ ℕ ↦ t.sum fun _ n ↦ n)
            (mem_support_iff.mpr hs)
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at this
          exact this.trans hg_deg
        have hI : ∀ n, ∀ h ∈ Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) k)) ^ n,
            ∀ t ∈ h.support, n ≤ t 0 + t 1 := fun n ↦ by
          induction n with
          | zero => intro _ _ _ _; omega
          | succ n ihn =>
            intro h hh; rw [pow_succ] at hh
            refine Submodule.mul_induction_on hh (fun p hp q hq t ht ↦ ?_)
              (fun _ _ hp hq t ht ↦ (Finset.mem_union.mp (support_add ht)).elim (hp t) (hq t))
            have hq_ge : ∀ u ∈ q.support, 1 ≤ u 0 + u 1 := fun u hu ↦ by
              have hq0 : q.coeff 0 = 0 := by
                have hev : eval (0 : Fin 2 → k) q = 0 := by
                  refine Submodule.span_induction (by rintro _ (rfl | rfl) <;> simp) (map_zero _)
                    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
                    (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hq
                rwa [eval_zero] at hev
              by_contra hlt; apply mem_support_iff.mp hu
              have hu0 : u 0 = 0 ∧ u 1 = 0 := by omega
              rw [show u = 0 by ext i; fin_cases i <;> simp [hu0.1, hu0.2], hq0]
            obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_add.mp (support_mul p q ht)
            have := ihn p hp t₁ ht₁; have := hq_ge t₂ ht₂; simp; omega
        have hge := hI m g hg_mem s (mem_support_iff.mpr hs)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
        simp; omega
      let La : Fin 3 → k := ![1, 0, -a₀]
      let Lb : Fin 3 → k := ![0, 1, -b₀]
      have hLa : La ∈ W := by
        change dehomog2 k (lipLinF La) ∈ 𝔪
        rw [show dehomog2 k (lipLinF La) = aP by
          rw [haP_eq]; simp [La, lipLinF, Fin.sum_univ_three, dehomog2, sub_eq_add_neg]]
        exact haP_mem
      have hLb : Lb ∈ W := by
        change dehomog2 k (lipLinF Lb) ∈ 𝔪
        rw [show dehomog2 k (lipLinF Lb) = aR by
          rw [haR_eq]; simp [Lb, lipLinF, Fin.sum_univ_three, dehomog2, sub_eq_add_neg]]
        exact haR_mem
      have hF_eq : F = aeval ![lipLinF La, lipLinF Lb] g := by
        have hhom : (aeval ![lipLinF La, lipLinF Lb] g).IsHomogeneous m := by
          rw [g.as_sum, map_sum]; refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
          have hdeg : s 0 + s 1 = m := by
            have := hg_hom (mem_support_iff.mp hs)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
              Fin.sum_univ_two] at this
            simpa using this
          rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
          simpa [zero_add, hdeg] using (isHomogeneous_C (Fin 3) (g.coeff s)).mul
            (((linForm_isHomogeneous La).pow (s 0)).mul ((linForm_isHomogeneous Lb).pow (s 1)))
        rw [← homog2_dehomog2 hF, ← homog2_dehomog2 hhom]; congr 1
        have hcomp1 : (dehomog2 k).comp (aeval ![lipLinF La, lipLinF Lb]) =
            aeval ![X 0 - C a₀, X 1 - C b₀] := by
          ext i; fin_cases i <;>
            simp [La, Lb, lipLinF, Fin.sum_univ_three, dehomog2, sub_eq_add_neg]
        have hcomp2 : (aeval ![X 0 - C a₀, X 1 - C b₀]).comp (aeval ![X 0 + C a₀, X 1 + C b₀]) =
            AlgHom.id k _ := by ext i; fin_cases i <;> simp
        change dehomog2 k F = ((dehomog2 k).comp (aeval ![lipLinF La, lipLinF Lb]))
          (aeval ![X 0 + C a₀, X 1 + C b₀] (dehomog2 k F))
        rw [hcomp1, ← AlgHom.comp_apply, hcomp2]; rfl
      rw [hF_eq, g.as_sum, map_sum]
      refine Subalgebra.sum_mem _ fun s _ ↦ ?_
      rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.mul_mem _
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem lipLinF hLa)) _)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem lipLinF hLb)) _))

/-- **Ridge Theorem Corollary (`τ = 3`)**: If `τ(F) = 3`, then NO closed point of the affine chart
`X₂ = 1` of `ℙ²_k` can have multiplicity `m` (`dehomog2 k F ∉ 𝔪 ^ m` for every maximal ideal
`𝔪 ⊂ k[x, y]`). -/
theorem not_dehomog2_mem_max_pow_of_tau_eq_three {F : MvPolynomial (Fin 3) k} {m : ℕ}
    (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (hm : 1 ≤ m) (htau : tau F = 3)
    (𝔪 : Ideal (MvPolynomial (Fin 2) k)) [𝔪.IsMaximal] :
    dehomog2 k F ∉ 𝔪 ^ m := fun hmem ↦ by
  have hridge := ridge_theorem_affine hF hF0 hm 𝔪 hmem
  have htop : directrix F = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [tau, Module.finrank_fin_fun] using htau)
  have h1 : (1 : MvPolynomial (Fin 2) k) ∈ 𝔪 := by
    simpa [lipLinF, Fin.sum_univ_three, dehomog2] using hridge ![0, 0, 1] (htop ▸ Submodule.mem_top)
  exact ‹𝔪.IsMaximal›.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1)

/-- **Ridge Theorem Corollary (`τ = 2`)**: If `τ(F) = 2` and `dehomog2 k F ∈ 𝔪 ^ m`, then `𝔪` is
the UNIQUE `k`-rational point `Ideal.span {X 0 - C a, X 1 - C b}` cut out by `directrix F`
(so `k[x, y] / 𝔪 ≅ k`, with no residue field extension!). -/
theorem eq_span_rational_of_tau_eq_two {F : MvPolynomial (Fin 3) k} {m : ℕ}
    (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (hm : 1 ≤ m) (htau : tau F = 2)
    (𝔪 : Ideal (MvPolynomial (Fin 2) k)) [𝔪.IsMaximal]
    (hmem : dehomog2 k F ∈ 𝔪 ^ m) :
    ∃! p : k × k, 𝔪 = Ideal.span {X 0 - C p.1, X 1 - C p.2} := by
  have hridge := ridge_theorem_affine hF hF0 hm 𝔪 hmem
  let W : Submodule k (Fin 3 → k) :=
    { carrier := {L | dehomog2 k (lipLinF L) ∈ 𝔪}
      zero_mem' := by simp [lipLinF]
      add_mem' := fun {a b} ha hb ↦ by
        simpa [lipLinF, map_add, add_mul, Finset.sum_add_distrib] using add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        change dehomog2 k (lipLinF (c • a)) ∈ 𝔪
        rw [show dehomog2 k (lipLinF (c • a)) = C c * dehomog2 k (lipLinF a) by
          simp [lipLinF, Finset.mul_sum, mul_assoc]]
        exact Ideal.mul_mem_left _ _ ha }
  have hW_lt : Module.finrank k W < 3 := by
    refine lt_of_le_of_ne (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le W)
      fun heq ↦ ?_
    have htop : W = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using heq)
    have h1 : (1 : MvPolynomial (Fin 2) k) ∈ 𝔪 := by
      simpa [W, lipLinF, Fin.sum_univ_three, dehomog2] using
        (htop ▸ Submodule.mem_top : (![0, 0, 1] : Fin 3 → k) ∈ W)
    exact ‹𝔪.IsMaximal›.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1)
  have hW2 : Module.finrank k W = 2 := by
    have hle : tau F ≤ Module.finrank k W := Submodule.finrank_mono hridge
    omega
  let _ : Field (MvPolynomial (Fin 2) k ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let ev : (Fin 3 → k) →ₗ[k] (MvPolynomial (Fin 2) k ⧸ 𝔪) :=
    { toFun := fun L ↦ Ideal.Quotient.mk 𝔪 (dehomog2 k (lipLinF L))
      map_add' := fun a b ↦ by simp [lipLinF, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply]
        have hlin : dehomog2 k (lipLinF (c • a)) = C c * dehomog2 k (lipLinF a) := by
          simp [lipLinF, Finset.mul_sum, mul_assoc]
        rw [hlin, map_mul, Algebra.smul_def]; rfl }
  have hker : LinearMap.ker ev = W := by ext L; exact Ideal.Quotient.eq_zero_iff_mem
  have hrank : Module.finrank k (LinearMap.range ev) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker ev
    rw [hker, hW2, Module.finrank_fin_fun] at h; omega
  have hrange : LinearMap.range ev = Submodule.span k {(1 : MvPolynomial (Fin 2) k ⧸ 𝔪)} := by
    have h1mem : (1 : MvPolynomial (Fin 2) k ⧸ 𝔪) ∈ LinearMap.range ev :=
      ⟨![0, 0, 1], by simp [ev, lipLinF, Fin.sum_univ_three, dehomog2]⟩
    refine (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h1mem) ?_).symm
    rw [hrank, finrank_span_singleton one_ne_zero]
  have hx0 : Ideal.Quotient.mk 𝔪 (X 0) ∈ LinearMap.range ev :=
    ⟨![1, 0, 0], by simp [ev, lipLinF, Fin.sum_univ_three, dehomog2]⟩
  have hx1 : Ideal.Quotient.mk 𝔪 (X 1) ∈ LinearMap.range ev :=
    ⟨![0, 1, 0], by simp [ev, lipLinF, Fin.sum_univ_three, dehomog2]⟩
  rw [hrange] at hx0 hx1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx1
  have hC_smul (c : k) : Ideal.Quotient.mk 𝔪 (C c) = c • (1 : MvPolynomial (Fin 2) k ⧸ 𝔪) := by
    rw [Algebra.smul_def, mul_one]; rfl
  have hma : X 0 - C a ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.mp <| by
    rw [map_sub, hC_smul, ha, sub_self]
  have hmb : X 1 - C b ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.mp <| by
    rw [map_sub, hC_smul, hb, sub_self]
  have hm_eq : 𝔪 = Ideal.span {X 0 - C a, X 1 - C b} := by
    have hle : Ideal.span {X 0 - C a, X 1 - C b} ≤ 𝔪 :=
      Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)
    let φ : MvPolynomial (Fin 2) k →+* k := eval ![a, b]
    have hsurj : Function.Surjective φ := fun c ↦ ⟨C c, by simp [φ]⟩
    have hkerφ : RingHom.ker φ = Ideal.span {X 0 - C a, X 1 - C b} := by
      refine le_antisymm (fun g hg ↦ ?_)
        (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> simp [φ]))
      have hg' : eval ![a, b] g = 0 := hg
      have hsub : g - C (eval ![a, b] g) ∈ Ideal.span {X 0 - C a, X 1 - C b} := by
        rw [g.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun s _ ↦ ?_
        rw [eval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two,
          map_mul, map_mul, map_pow, map_pow, ← mul_sub]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        refine Ideal.mul_mem_left _ _ ?_
        obtain ⟨q0, hq0⟩ := sub_dvd_pow_sub_pow (X 0 : MvPolynomial (Fin 2) k) (C a) (s 0)
        obtain ⟨q1, hq1⟩ := sub_dvd_pow_sub_pow (X 1 : MvPolynomial (Fin 2) k) (C b) (s 1)
        rw [show (X 0 ^ s 0 * X 1 ^ s 1 - C a ^ s 0 * C b ^ s 1 : MvPolynomial (Fin 2) k) =
            (X 0 ^ s 0 - C a ^ s 0) * X 1 ^ s 1 + C a ^ s 0 * (X 1 ^ s 1 - C b ^ s 1) by ring,
          hq0, hq1]
        exact add_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
            (Ideal.subset_span (by simp))))
          (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
      simpa [hg'] using hsub
    have hmax : (Ideal.span {X 0 - C a, X 1 - C b} : Ideal (MvPolynomial (Fin 2) k)).IsMaximal :=
      hkerφ ▸ RingHom.ker_isMaximal_of_surjective φ hsurj
    exact (hmax.eq_of_le ‹𝔪.IsMaximal›.ne_top hle).symm
  refine ⟨(a, b), hm_eq, fun ⟨a', b'⟩ h' ↦ ?_⟩
  have h1 : C (a - a') ∈ 𝔪 := by
    rw [map_sub, show (C a - C a' : MvPolynomial (Fin 2) k) = (X 0 - C a') - (X 0 - C a) by ring]
    exact sub_mem (h' ▸ Ideal.subset_span (by simp)) hma
  have h2 : C (b - b') ∈ 𝔪 := by
    rw [map_sub, show (C b - C b' : MvPolynomial (Fin 2) k) = (X 1 - C b') - (X 1 - C b) by ring]
    exact sub_mem (h' ▸ Ideal.subset_span (by simp)) hmb
  have hzero (c : k) (hc : C c ∈ 𝔪) : c = 0 := by
    by_contra hne
    exact ‹𝔪.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem _ hc
      ((isUnit_iff_ne_zero.mpr hne).map C))
  exact Prod.ext (sub_eq_zero.mp (hzero _ h1)).symm (sub_eq_zero.mp (hzero _ h2)).symm

/-- Symmetric dehomogenization on any of the three affine charts `X_j = 1` of `ℙ²_k`:
`dehomogChart j` maps `X_j ↦ 1` and the other two variables to `X 0, X 1`. -/
@[expose] noncomputable def dehomogChart (k : Type*) [CommSemiring k] (j : Fin 3) :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  (dehomog2 k).comp (rename (Equiv.swap j 2))

/-- **Arbitrary-Field Ridge Theorem across all three affine charts of `ℙ²_k`**:
For ANY field `k`, ANY chart `j : Fin 3` (`X_j = 1`), ANY nonzero homogeneous `F` of degree
`m ≥ 1`, and ANY maximal ideal `𝔪 ⊂ k[x, y]` with `dehomogChart k j F ∈ 𝔪 ^ m`, every linear form
`L ∈ directrix F` satisfies `dehomogChart k j (lipLinF L) ∈ 𝔪`. -/
theorem ridge_theorem_proj2 {F : MvPolynomial (Fin 3) k} {m : ℕ}
    (hF : F.IsHomogeneous m) (hF0 : F ≠ 0) (hm : 1 ≤ m) (j : Fin 3)
    (𝔪 : Ideal (MvPolynomial (Fin 2) k)) [𝔪.IsMaximal]
    (hmem : dehomogChart k j F ∈ 𝔪 ^ m) :
    ∀ L ∈ directrix F, dehomogChart k j (lipLinF L) ∈ 𝔪 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap j 2
  let F' : MvPolynomial (Fin 3) k := rename σ F
  have hF' : F'.IsHomogeneous m := by
    dsimp only [F']; rw [F.as_sum, map_sum]; refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    rw [rename_monomial]
    intro t ht
    rw [coeff_monomial] at ht; split_ifs at ht with hts
    · subst hts
      have hdeg := hF (mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp),
        ← Finsupp.weight_apply]; exact hdeg
    · exact absurd rfl ht
  have hF'0 : F' ≠ 0 := fun h0 ↦ hF0 <| by
    have := congrArg (rename σ.symm) h0
    simpa [F', rename_rename] using this
  have hridge := ridge_theorem_affine hF' hF'0 hm 𝔪 hmem
  intro L hL
  let L' : Fin 3 → k := L ∘ σ.symm
  have hL'_mem : L' ∈ directrix F' := fun v' hv' ↦ by
    let v : Fin 3 → k := v' ∘ σ
    have hv : v ∈ translationSpace F := by
      let ψ : MvPolynomial (Fin 3 ⊕ Unit) k →ₐ[k] MvPolynomial (Fin 3 ⊕ Unit) k :=
        rename (Equiv.sumCongr σ.symm (Equiv.refl Unit))
      have h1 := congrArg ψ hv'
      have hL1 : ψ (aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C (v' i) * X (Sum.inr ())) F') =
          aeval (fun i : Fin 3 ↦ X (Sum.inl i) + C (v i) * X (Sum.inr ())) F := by
        dsimp only [F']; rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
        congr 1; ext i; simp [ψ, v]
      have hR1 : ψ (aeval (fun i : Fin 3 ↦ X (Sum.inl i)) F') =
          aeval (fun i : Fin 3 ↦ X (Sum.inl i)) F := by
        dsimp only [F']; rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
        congr 1; ext i; simp [ψ]
      rwa [hL1, hR1] at h1
    have h0 := hL v hv; rw [← Equiv.sum_comp σ.symm] at h0; simpa [L', v] using h0
  have hlin : rename σ (lipLinF L) = lipLinF L' := by
    simp only [lipLinF, map_sum, map_mul, rename_C, rename_X]
    rw [← Equiv.sum_comp σ.symm]; simp [L']
  rw [dehomogChart, AlgHom.comp_apply]; change dehomog2 k (rename σ (lipLinF L)) ∈ 𝔪
  rw [hlin]; exact hridge L' hL'_mem
end DirectrixAndRidge
end
end AlgebraicGeometry
