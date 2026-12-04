module

public import PaperLib.LinearAlgebra.Matrix.SymplecticJordanChevalley

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Symplectic Darboux Bases and Orthogonal Primary Splitting in $\mathrm{GSp}(2r, F)^\gamma$

This module establishes two structural results for alternating spaces and general symplectic
similitude groups $\mathrm{GSp}(2r, F)^\gamma$:

1. **Symplectic Darboux basis theorem**: every finite-dimensional nondegenerate alternating space
   $(V, \omega)$ over an arbitrary field $K$ has even dimension $2m$ and admits a symplectic basis
   indexed by `Fin m ⊕ Fin m` whose Gram matrix is `Matrix.J (Fin m) K`.
2. **Orthogonal primary splitting**: for coprime monic polynomials $P_1, P_2 \in F[X]$ of degrees
   $2r_1, 2r_2$ with $P_1 \mid \mathrm{gammaDualRaw}\,\gamma\,P_1$, the characteristic-polynomial
   fibers in $\mathrm{GSp}(2r, F)^\gamma$ satisfy
   $$\#\mathcal{F}(2(r_1 + r_2), P_1 P_2) \cdot \#\mathrm{Sp}(2r_1, F) \cdot
     \#\mathrm{Sp}(2r_2, F) =
     \#\mathrm{Sp}(2(r_1 + r_2), F) \cdot \#\mathcal{F}(2r_1, P_1) \cdot
     \#\mathcal{F}(2r_2, P_2).$$

## Main definitions

* `PaperLib.Matrix.sumSympEquiv`: canonical index equivalence regrouping
  `(Fin r₁ ⊕ Fin r₁) ⊕ (Fin r₂ ⊕ Fin r₂)` into `Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)`.
* `PaperLib.Matrix.blockDiagSymp`: orthogonal block-diagonal embedding
  $M_{2r_1}(F) \times M_{2r_2}(F) \to M_{2(r_1 + r_2)}(F)$ compatible with `Matrix.J`.

## Main results

* `PaperLib.Matrix.exists_symplectic_basis_of_alternating`: symplectic Darboux basis theorem.
* `PaperLib.Matrix.irreducible_dvd_of_dvd_charpoly_of_aeval_eq_zero`: every irreducible factor of
  `A.charpoly` divides any polynomial annihilating `A`.
* `PaperLib.Matrix.card_isGSpMatrix_charpoly_mul_of_isCoprime`: exact multiplicativity of
  characteristic-polynomial fiber ratios across coprime $\gamma$-self-dual factors.

## References

* N. Chavdarov, *The generic irreducibility of the numerator of the zeta function in a family of
  curves with large monodromy*, Duke Math. J. 87 (1997), no. 1, 151–180, §3.
* D. E. Taylor, *The Geometry of the Classical Groups*, Heldermann Verlag, 1992, Chapter 8.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

/-! ### 1. Symplectic Darboux Basis Theorem -/

section DarbouxBasis

universe u v

/-- **Symplectic Darboux basis theorem**: every finite-dimensional nondegenerate alternating space
$(V, \omega)$ over an arbitrary field $K$ has even dimension $2m$ and admits a symplectic basis
indexed by `Fin m ⊕ Fin m` whose Gram matrix is `Matrix.J (Fin m) K`. -/
theorem exists_symplectic_basis_of_alternating {K : Type u} {V : Type v} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (ω : V →ₗ[K] V →ₗ[K] K)
    (halt : ∀ x : V, ω x x = 0)
    (hnd : ∀ x : V, (∀ y : V, ω x y = 0) → x = 0) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) K V),
      Module.finrank K V = 2 * m ∧
      ∀ i j : Fin m ⊕ Fin m, ω (b i) (b j) = _root_.Matrix.J (Fin m) K i j := by
  suffices hmain : ∀ n : ℕ, ∀ {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = n →
      ∀ (ωW : W →ₗ[K] W →ₗ[K] K),
        (∀ x : W, ωW x x = 0) →
        (∀ x : W, (∀ y : W, ωW x y = 0) → x = 0) →
        ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) K W),
          n = 2 * m ∧ ∀ i j : Fin m ⊕ Fin m, ωW (b i) (b j) = _root_.Matrix.J (Fin m) K i j by
    exact hmain (Module.finrank K V) rfl ω halt hnd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hn ωW haltW hndW
    have hskewW : ∀ x y : W, ωW y x = -ωW x y := fun x y ↦ by
      have h0 := haltW (x + y)
      simp only [map_add, LinearMap.add_apply, haltW x, haltW y, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    match n with
    | 0 =>
      have : Subsingleton W := (Module.finrank_zero_iff (R := K) (M := W)).mp hn
      refine ⟨0, Module.Basis.mk (R := K) (v := fun _ : Fin 0 ⊕ Fin 0 ↦ (0 : W)) ?_ ?_, rfl, ?_⟩
      · exact linearIndependent_empty_type
      · intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
      · intro i; exact i.elim finZeroElim finZeroElim
    | 1 =>
      exfalso
      have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hn
      obtain ⟨e, he⟩ := exists_ne (0 : W)
      have hspan : Submodule.span K ({e} : Set W) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton he, hn]
      have hzero : ∀ y : W, ωW e y = 0 := by
        intro y
        have hy : y ∈ Submodule.span K ({e} : Set W) := by rw [hspan]; trivial
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [map_smul, smul_eq_mul, haltW e, mul_zero]
      exact he (hndW e hzero)
    | k + 2 =>
      have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (M := W) (by omega)
      obtain ⟨e₀, he₀⟩ := exists_ne (0 : W)
      have hex_f : ∃ y : W, ωW y e₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact he₀ (hndW e₀ fun y ↦ by rw [← neg_eq_zero, ← hskewW, h y])
      obtain ⟨y₀, hy₀⟩ := hex_f
      let f₀ : W := (ωW y₀ e₀)⁻¹ • y₀
      have hfe : ωW f₀ e₀ = 1 := by
        dsimp only [f₀]
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀]
      have hef : ωW e₀ f₀ = -1 := by rw [hskewW, hfe]
      let φ : W →ₗ[K] K × K :=
        { toFun := fun x ↦ (ωW x e₀, ωW x f₀)
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp }
      have hφ_surj : Function.Surjective φ := fun ⟨a, b⟩ ↦ by
        refine ⟨a • f₀ - b • e₀, ?_⟩
        apply Prod.ext
        · dsimp only [φ]; simp [map_sub, map_smul, hfe, haltW e₀]
        · dsimp only [φ]; simp [map_sub, map_smul, hef, haltW f₀]
      let U : Submodule K W := LinearMap.ker φ
      have hU_dim : Module.finrank K U = k := by
        have hrg : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        rw [hrg, finrank_top, Module.finrank_prod, Module.finrank_self, hn] at hrk
        dsimp only [U]
        omega
      let ωU : U →ₗ[K] U →ₗ[K] K :=
        { toFun := fun x ↦ (ωW x.1).comp U.subtype
          map_add' := fun x y ↦ by ext z; simp
          map_smul' := fun c x ↦ by ext z; simp }
      have haltU : ∀ x : U, ωU x x = 0 := fun x ↦ haltW x.1
      have hndU : ∀ x : U, (∀ y : U, ωU x y = 0) → x = 0 := by
        intro x hx
        apply Subtype.ext
        apply hndW x.1
        intro z
        let z' : W := z - (ωW z e₀) • f₀ + (ωW z f₀) • e₀
        have hz'U : z' ∈ U := by
          change φ z' = 0
          apply Prod.ext
          · dsimp only [φ, z']; simp [hfe, haltW e₀]
          · dsimp only [φ, z']; simp [hef, haltW f₀]
        have hx0 : ωW x.1 z' = 0 := hx ⟨z', hz'U⟩
        have hxe : ωW x.1 e₀ = 0 := congrArg Prod.fst x.2
        have hxf : ωW x.1 f₀ = 0 := congrArg Prod.snd x.2
        dsimp only [z'] at hx0
        simpa [map_add, map_sub, map_smul, hxe, hxf] using hx0
      obtain ⟨m, bU, hk_eq, hbU⟩ := ih k (by omega) hU_dim ωU haltU hndU
      let v : Fin (m + 1) ⊕ Fin (m + 1) → W := fun
        | Sum.inl i => Fin.cases e₀ (fun j ↦ (bU (Sum.inl j) : W)) i
        | Sum.inr i => Fin.cases f₀ (fun j ↦ (bU (Sum.inr j) : W)) i
      have hv_gram : ∀ i j : Fin (m + 1) ⊕ Fin (m + 1),
          ωW (v i) (v j) = _root_.Matrix.J (Fin (m + 1)) K i j := by
        intro i j
        have hU_e : ∀ t, ωW (bU t : W) e₀ = 0 := fun t ↦ congrArg Prod.fst (bU t).2
        have hU_f : ∀ t, ωW (bU t : W) f₀ = 0 := fun t ↦ congrArg Prod.snd (bU t).2
        have he_U : ∀ t, ωW e₀ (bU t : W) = 0 := fun t ↦ by rw [hskewW, hU_e, neg_zero]
        have hf_U : ∀ t, ωW f₀ (bU t : W) = 0 := fun t ↦ by rw [hskewW, hU_f, neg_zero]
        cases i with
        | inl i =>
          cases j with
          | inl j =>
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp [v, haltW e₀, Matrix.J]
            · simp [v, he_U, Matrix.J]
            · simp [v, hU_e, Matrix.J]
            · have := hbU (Sum.inl i') (Sum.inl j')
              simpa [v, ωU, Matrix.J] using this
          | inr j =>
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp [v, hef, Matrix.J]
            · simp [v, he_U, Matrix.J, (Fin.succ_ne_zero _).symm]
            · simp [v, hU_f, Matrix.J, Fin.succ_ne_zero]
            · have := hbU (Sum.inl i') (Sum.inr j')
              simpa [v, ωU, Matrix.J, Matrix.one_apply, Fin.succ_inj] using this
        | inr i =>
          cases j with
          | inl j =>
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp [v, hfe, Matrix.J]
            · simp [v, hf_U, Matrix.J, (Fin.succ_ne_zero _).symm]
            · simp [v, hU_e, Matrix.J, Fin.succ_ne_zero]
            · have := hbU (Sum.inr i') (Sum.inl j')
              simpa [v, ωU, Matrix.J, Matrix.one_apply, Fin.succ_inj] using this
          | inr j =>
            refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
            · simp [v, haltW f₀, Matrix.J]
            · simp [v, hf_U, Matrix.J]
            · simp [v, hU_f, Matrix.J]
            · have := hbU (Sum.inr i') (Sum.inr j')
              simpa [v, ωU, Matrix.J] using this
      have hv_li : LinearIndependent K v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        cases i with
        | inl i =>
          have h0 := congrArg (fun x ↦ ωW (v (Sum.inr i)) x) hc
          simp only [map_sum, map_smul, map_zero, smul_eq_mul, hv_gram] at h0
          rw [Finset.sum_eq_single (Sum.inl i)] at h0
          · simpa [Matrix.J] using h0
          · intro j _ hji
            cases j with
            | inl j =>
              have hne : i ≠ j := fun h ↦ hji (by rw [h])
              simp [Matrix.J, hne]
            | inr j => simp [Matrix.J]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        | inr i =>
          have h0 := congrArg (fun x ↦ ωW (v (Sum.inl i)) x) hc
          simp only [map_sum, map_smul, map_zero, smul_eq_mul, hv_gram] at h0
          rw [Finset.sum_eq_single (Sum.inr i)] at h0
          · simpa [Matrix.J] using h0
          · intro j _ hji
            cases j with
            | inl j => simp [Matrix.J]
            | inr j =>
              have hne : i ≠ j := fun h ↦ hji (by rw [h])
              simp [Matrix.J, hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hcard : Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) = Module.finrank K W := by
        rw [Fintype.card_sum, Fintype.card_fin, hn, hk_eq]; omega
      let bW : Module.Basis (Fin (m + 1) ⊕ Fin (m + 1)) K W :=
        basisOfLinearIndependentOfCardEqFinrank hv_li hcard
      refine ⟨m + 1, bW, by omega, fun i j ↦ ?_⟩
      simpa [bW] using hv_gram i j

end DarbouxBasis

/-! ### 2. Orthogonal Block Decomposition and Primary Splitting -/

section PrimarySplitting

/-- Canonical index equivalence regrouping `(Fin r₁ ⊕ Fin r₁) ⊕ (Fin r₂ ⊕ Fin r₂)` into
`Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)` while preserving symplectic `J`-blocks. -/
@[expose] def sumSympEquiv (r₁ r₂ : ℕ) :
    (Fin r₁ ⊕ Fin r₁) ⊕ (Fin r₂ ⊕ Fin r₂) ≃ Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂) :=
  (Equiv.sumSumSumComm (Fin r₁) (Fin r₁) (Fin r₂) (Fin r₂)).trans
    (finSumFinEquiv.sumCongr finSumFinEquiv)

/-- Orthogonal block-diagonal embedding $M_{2r_1}(F) \times M_{2r_2}(F) \to M_{2(r_1 + r_2)}(F)$
compatible with `Matrix.J`. -/
@[expose] def blockDiagSymp {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (A₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F)
    (A₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F) :
    _root_.Matrix (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) F :=
  (Matrix.fromBlocks A₁ 0 0 A₂).submatrix
    (sumSympEquiv r₁ r₂).symm (sumSympEquiv r₁ r₂).symm

private theorem castAdd_ne_natAdd {r₁ r₂ : ℕ} (i : Fin r₁) (j : Fin r₂) :
    Fin.castAdd r₂ i ≠ Fin.natAdd r₁ j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem blockDiagSymp_J {F : Type*} [CommRing F] (r₁ r₂ : ℕ) :
    blockDiagSymp (_root_.Matrix.J (Fin r₁) F) (_root_.Matrix.J (Fin r₂) F) =
      _root_.Matrix.J (Fin (r₁ + r₂)) F := by
  ext i j
  obtain ⟨a, rfl⟩ := (sumSympEquiv r₁ r₂).surjective i
  obtain ⟨b, rfl⟩ := (sumSympEquiv r₁ r₂).surjective j
  simp only [blockDiagSymp, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases a with (i₁ | i₁) | (i₂ | i₂) <;> rcases b with (j₁ | j₁) | (j₂ | j₂) <;>
    simp [sumSympEquiv, Matrix.J, Matrix.one_apply, finSumFinEquiv,
      castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm]

theorem blockDiagSymp_one {F : Type*} [CommRing F] (r₁ r₂ : ℕ) :
    blockDiagSymp (1 : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F)
      (1 : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F) = 1 := by
  ext i j
  obtain ⟨a, rfl⟩ := (sumSympEquiv r₁ r₂).surjective i
  obtain ⟨b, rfl⟩ := (sumSympEquiv r₁ r₂).surjective j
  simp only [blockDiagSymp, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases a with (i₁ | i₁) | (i₂ | i₂) <;> rcases b with (j₁ | j₁) | (j₂ | j₂) <;>
    simp [sumSympEquiv, Matrix.one_apply, finSumFinEquiv,
      castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm]

theorem blockDiagSymp_mul {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (A₁ B₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F)
    (A₂ B₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F) :
    blockDiagSymp A₁ A₂ * blockDiagSymp B₁ B₂ = blockDiagSymp (A₁ * B₁) (A₂ * B₂) := by
  dsimp only [blockDiagSymp]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

theorem blockDiagSymp_transpose {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (A₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F)
    (A₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F) :
    (blockDiagSymp A₁ A₂)ᵀ = blockDiagSymp A₁ᵀ A₂ᵀ := by
  dsimp only [blockDiagSymp]
  rw [Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]
  simp

theorem blockDiagSymp_smul {F : Type*} [CommRing F] {r₁ r₂ : ℕ} (c : F)
    (A₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F)
    (A₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F) :
    c • blockDiagSymp A₁ A₂ = blockDiagSymp (c • A₁) (c • A₂) := by
  ext i j
  obtain ⟨a, rfl⟩ := (sumSympEquiv r₁ r₂).surjective i
  obtain ⟨b, rfl⟩ := (sumSympEquiv r₁ r₂).surjective j
  rcases a with (i₁ | i₁) | (i₂ | i₂) <;> rcases b with (j₁ | j₁) | (j₂ | j₂) <;>
    simp [blockDiagSymp]

theorem blockDiagSymp_eq_iff {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    {A₁ B₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F}
    {A₂ B₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F} :
    blockDiagSymp A₁ A₂ = blockDiagSymp B₁ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      have := congrFun (congrFun h (sumSympEquiv r₁ r₂ (Sum.inl i)))
        (sumSympEquiv r₁ r₂ (Sum.inl j))
      simpa [blockDiagSymp] using this
    · ext i j
      have := congrFun (congrFun h (sumSympEquiv r₁ r₂ (Sum.inr i)))
        (sumSympEquiv r₁ r₂ (Sum.inr j))
      simpa [blockDiagSymp] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem blockDiagSymp_charpoly {F : Type*} [CommRing F] {r₁ r₂ : ℕ}
    (A₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F)
    (A₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F) :
    (blockDiagSymp A₁ A₂).charpoly = A₁.charpoly * A₂.charpoly := by
  dsimp only [blockDiagSymp]
  have h1 : ((Matrix.fromBlocks A₁ 0 0 A₂).submatrix (sumSympEquiv r₁ r₂).symm
      (sumSympEquiv r₁ r₂).symm).charpoly =
      (Matrix.fromBlocks A₁ 0 0 A₂).charpoly :=
    Matrix.charpoly_reindex (sumSympEquiv r₁ r₂) (Matrix.fromBlocks A₁ 0 0 A₂)
  rw [h1, Matrix.charpoly_fromBlocks_zero₁₂]

theorem isGSpMatrix_blockDiagSymp_iff {F : Type*} [CommRing F] {r₁ r₂ : ℕ} {γ : F}
    {A₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F}
    {A₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F} :
    IsGSpMatrix (r₁ + r₂) γ (blockDiagSymp A₁ A₂) ↔
      IsGSpMatrix r₁ γ A₁ ∧ IsGSpMatrix r₂ γ A₂ := by
  simp only [isGSpMatrix_iff]
  rw [← blockDiagSymp_J r₁ r₂, blockDiagSymp_transpose, blockDiagSymp_mul, blockDiagSymp_mul,
    blockDiagSymp_smul, blockDiagSymp_eq_iff]

/-- Every irreducible factor of `A.charpoly` divides any polynomial annihilating `A`. -/
theorem irreducible_dvd_of_dvd_charpoly_of_aeval_eq_zero {F : Type*} [Field F] {n : Type*}
    [Fintype n] [DecidableEq n] {A : _root_.Matrix n n F} {P p : F[X]}
    (hAP : Polynomial.aeval A P = 0) (hp : Irreducible p) (hdiv : p ∣ A.charpoly) :
    p ∣ P := by
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have hdeg_pos : 0 < p.natDegree := hp.natDegree_pos
  have hmap_deg : (p.map ι).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective ι.injective]
    exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos)
  obtain ⟨μ, hμ_root⟩ := IsAlgClosed.exists_root (p.map ι) hmap_deg
  have hchar_root : ((A.map ι).charpoly).IsRoot μ := by
    obtain ⟨q, hq⟩ := hdiv
    rw [Polynomial.IsRoot.def, Matrix.charpoly_map, hq, Polynomial.map_mul,
      Polynomial.eval_mul, hμ_root, zero_mul]
  have hdet_zero : (Matrix.scalar n μ - A.map ι).det = 0 := by
    have h1 : (A.map ι).charpoly.eval μ = 0 := hchar_root
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det] at h1
    convert h1 using 2
    ext i j
    by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal, h]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  have heig : (A.map ι) *ᵥ v = μ • v := by
    have h1 : (Matrix.scalar n μ) *ᵥ v - (A.map ι) *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv
    have h2 : (Matrix.scalar n μ) *ᵥ v = μ • v := by
      ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [h2] at h1
    exact (sub_eq_zero.mp h1).symm
  have haeval_v : ∀ q : F[X], (Polynomial.aeval (A.map ι) q) *ᵥ v =
      (Polynomial.aeval μ q) • v := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [map_add, Matrix.add_mulVec, add_smul, ih₁, ih₂]
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
      have hpow : ∀ t : ℕ, ((A.map ι) ^ t) *ᵥ v = μ ^ t • v := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ, pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, iht,
            smul_smul, mul_comm]
      rw [hpow k]
      ext i
      simp [Algebra.smul_def, mul_assoc]
  have hhom : ∀ q : F[X], Polynomial.aeval (A.map ι) q = (Polynomial.aeval A q).map ι := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, map_add, Matrix.map_add _ (map_add ι), ih₁, ih₂]
    | monomial k c =>
      have hpow_map : (A.map ι) ^ k = (A ^ k).map ι := by
        induction k with
        | zero => exact (Matrix.map_one _ (map_zero ι) (map_one ι)).symm
        | succ k ihk => rw [pow_succ, pow_succ, ihk, ← Matrix.map_mul]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      have h1 : (algebraMap F (_root_.Matrix n n F)) c * A ^ k = c • A ^ k := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
      have h2 : (algebraMap F (_root_.Matrix n n K)) c * (A.map ι) ^ k = c • (A.map ι) ^ k := by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
      rw [h1, h2, hpow_map]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, ι]
      exact Algebra.smul_def c ((A ^ k) i j |> algebraMap F K)
  have hP_map : Polynomial.aeval (A.map ι) P = 0 := by
    rw [hhom P, hAP, Matrix.map_zero _ (map_zero ι)]
  have hPμ : Polynomial.aeval μ P = 0 := by
    have h0 := haeval_v P
    rw [hP_map, Matrix.zero_mulVec] at h0
    exact (smul_eq_zero.mp h0.symm).resolve_right hv0
  have hpμ : Polynomial.aeval μ p = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hμ_root
  have hint : IsIntegral F μ := by
    refine ⟨p * Polynomial.C p.leadingCoeff⁻¹, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero)]
    · rw [Polynomial.eval₂_mul, Polynomial.eval₂_eq_eval_map, hμ_root, zero_mul]
  have hmin_p : minpoly F μ ∣ p := minpoly.dvd F μ hpμ
  have hmin_P : minpoly F μ ∣ P := minpoly.dvd F μ hPμ
  have hmin_nu : ¬ IsUnit (minpoly F μ) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos := minpoly.natDegree_pos hint
    omega
  obtain ⟨u, hu⟩ := hmin_p
  rcases hp.isUnit_or_isUnit hu with h1 | h2
  · exact absurd h1 hmin_nu
  · obtain ⟨u', hu'⟩ := h2
    have hp_dvd_min : p ∣ minpoly F μ := ⟨((u'⁻¹ : F[X]ˣ) : F[X]), by
      rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]⟩
    exact hp_dvd_min.trans hmin_P

/-- **Orthogonal primary splitting for characteristic-polynomial fibers in
$\mathrm{GSp}(2r, F)^\gamma$**: if $P_1, P_2 \in F[X]$ are coprime monic polynomials of degrees
$2r_1, 2r_2$ such that $P_1$ is $\gamma$-self-dual ($P_1 \mid \mathrm{gammaDualRaw}\,\gamma\,P_1$),
then
$$\#\mathcal{F}(2(r_1 + r_2), P_1 P_2) \cdot \#\mathrm{Sp}(2r_1, F) \cdot \#\mathrm{Sp}(2r_2, F)
  = \#\mathrm{Sp}(2(r_1 + r_2), F) \cdot
    \#\mathcal{F}(2r_1, P_1) \cdot \#\mathcal{F}(2r_2, P_2).$$ -/
theorem card_isGSpMatrix_charpoly_mul_of_isCoprime {F : Type*} [Field F] [Finite F]
    {r₁ r₂ : ℕ} {γ : F} (hγ : γ ≠ 0) {P₁ P₂ : F[X]}
    (hmon₁ : P₁.Monic)
    (hdeg₁ : P₁.natDegree = 2 * r₁) (hdeg₂ : P₂.natDegree = 2 * r₂)
    (hcop : IsCoprime P₁ P₂) (hself₁ : P₁ ∣ gammaDualRaw γ P₁) :
    Nat.card {A : _root_.Matrix (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂))
        (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) F //
        IsGSpMatrix (r₁ + r₂) γ A ∧ A.charpoly = P₁ * P₂} *
      (Nat.card (symplecticGroup (Fin r₁) F) * Nat.card (symplecticGroup (Fin r₂) F)) =
    Nat.card (symplecticGroup (Fin (r₁ + r₂)) F) *
      (Nat.card {A₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F //
          IsGSpMatrix r₁ γ A₁ ∧ A₁.charpoly = P₁} *
       Nat.card {A₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F //
          IsGSpMatrix r₂ γ A₂ ∧ A₂.charpoly = P₂}) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let G := symplecticGroup (Fin (r₁ + r₂)) F
  let G₁ := symplecticGroup (Fin r₁) F
  let G₂ := symplecticGroup (Fin r₂) F
  let X := {A : _root_.Matrix (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂))
      (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) F //
      IsGSpMatrix (r₁ + r₂) γ A ∧ A.charpoly = P₁ * P₂}
  let Y₁ := {A₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F //
      IsGSpMatrix r₁ γ A₁ ∧ A₁.charpoly = P₁}
  let Y₂ := {A₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F //
      IsGSpMatrix r₂ γ A₂ ∧ A₂.charpoly = P₂}
  let Y := Y₁ × Y₂
  let emb : G₁ × G₂ →* G :=
    { toFun := fun ⟨g₁, g₂⟩ ↦
        ⟨blockDiagSymp g₁.1 g₂.1,
          isGSpMatrix_one_iff_mem_symplecticGroup.mp (isGSpMatrix_blockDiagSymp_iff.mpr
            ⟨isGSpMatrix_one_iff_mem_symplecticGroup.mpr g₁.2,
             isGSpMatrix_one_iff_mem_symplecticGroup.mpr g₂.2⟩)⟩
      map_one' := Subtype.ext (blockDiagSymp_one r₁ r₂)
      map_mul' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ Subtype.ext (blockDiagSymp_mul a₁.1 b₁.1 a₂.1 b₂.1).symm }
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
    have hp := blockDiagSymp_eq_iff.mp (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext hp.1) (Subtype.ext hp.2)
  let H : Subgroup G := emb.range
  have hH_card : Nat.card H = Nat.card G₁ * Nat.card G₂ := by
    rw [← Nat.card_prod]
    exact (Nat.card_congr (Equiv.ofInjective emb hemb_inj)).symm
  let eH : H ≃ G₁ × G₂ := (Equiv.ofInjective emb hemb_inj).symm
  have heH_emb : ∀ h : H, emb (eH h) = h.1 := fun h ↦
    congrArg Subtype.val ((Equiv.ofInjective emb hemb_inj).apply_symm_apply h)
  have heH_spec : ∀ h : H, h.1.1 = blockDiagSymp (eH h).1.1 (eH h).2.1 := fun h ↦
    (congrArg Subtype.val (heH_emb h)).symm
  have heH_inv : ∀ h : H, eH h⁻¹ = ((eH h).1⁻¹, (eH h).2⁻¹) := fun h ↦ by
    apply hemb_inj
    rw [heH_emb h⁻¹, show ((eH h).1⁻¹, (eH h).2⁻¹) = (eH h)⁻¹ from rfl, map_inv, heH_emb h]
    rfl
  have heH_inv_spec : ∀ h : H, (h⁻¹.1.1 : _root_.Matrix _ _ F) =
      blockDiagSymp ((eH h).1⁻¹).1 ((eH h).2⁻¹).1 := fun h ↦ by
    rw [heH_spec h⁻¹, heH_inv h]
  let conjMat : ∀ {m : ℕ} (g : symplecticGroup (Fin m) F)
      (A : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F),
      _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F :=
    fun g A ↦ g.1 * A * (g⁻¹).1
  have hconj_gsp : ∀ {m : ℕ} (g : symplecticGroup (Fin m) F)
      {A : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F},
      IsGSpMatrix m γ A → IsGSpMatrix m γ (conjMat g A) := by
    intro m g A hA
    have hg : IsGSpMatrix m 1 g.1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr g.2
    have hgi : IsGSpMatrix m 1 (g⁻¹).1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr (g⁻¹).2
    simpa [conjMat] using (hg.mul hA).mul hgi
  have hconj_char : ∀ {m : ℕ} (g : symplecticGroup (Fin m) F)
      (A : _root_.Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F),
      (conjMat g A).charpoly = A.charpoly := by
    intro m g A
    dsimp only [conjMat]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have h1 : ((g⁻¹).1 : _root_.Matrix _ _ F) * g.1 = 1 :=
      congrArg (fun x : symplecticGroup (Fin m) F ↦ x.1) (inv_mul_cancel g)
    rw [h1, Matrix.one_mul]
  let act : H → Y → Y := fun h ⟨A₁, A₂⟩ ↦
    (⟨conjMat (eH h).1 A₁.1, hconj_gsp _ A₁.2.1, by rw [hconj_char, A₁.2.2]⟩,
     ⟨conjMat (eH h).2 A₂.1, hconj_gsp _ A₂.2.1, by rw [hconj_char, A₂.2.2]⟩)
  let ψ : G × Y → X := fun ⟨g, A₁, A₂⟩ ↦
    ⟨conjMat g (blockDiagSymp A₁.1 A₂.1),
     hconj_gsp g (isGSpMatrix_blockDiagSymp_iff.mpr ⟨A₁.2.1, A₂.2.1⟩),
     by rw [hconj_char, blockDiagSymp_charpoly, A₁.2.2, A₂.2.2]⟩
  have hinv : ∀ (g : G) (y : Y) (h : H), ψ (g * h.1, act h⁻¹ y) = ψ (g, y) := by
    rintro g ⟨A₁, A₂⟩ h
    apply Subtype.ext
    dsimp only [ψ, act, conjMat]
    rw [heH_inv h, inv_inv, inv_inv]
    have hgh : ((g * h.1 : G).1 : _root_.Matrix _ _ F) = g.1 * h.1.1 := rfl
    have hghi : (((g * h.1)⁻¹ : G).1 : _root_.Matrix _ _ F) = h⁻¹.1.1 * (g⁻¹).1 := by
      rw [_root_.mul_inv_rev]; rfl
    rw [hgh, hghi, heH_spec h, heH_inv_spec h]
    set u1 : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F := (eH h).1.1
    set u1i : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F := ((eH h).1⁻¹).1
    set u2 : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F := (eH h).2.1
    set u2i : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F := ((eH h).2⁻¹).1
    have hblk :
        blockDiagSymp u1 u2 * blockDiagSymp (u1i * A₁.1 * u1) (u2i * A₂.1 * u2) *
            blockDiagSymp u1i u2i =
        blockDiagSymp A₁.1 A₂.1 := by
      rw [blockDiagSymp_mul, blockDiagSymp_mul]
      have hl1 : u1 * (u1i * A₁.1 * u1) * u1i = A₁.1 := by
        have hm1 : u1 * u1i = 1 :=
          congrArg (fun x : G₁ ↦ x.1) (mul_inv_cancel (eH h).1)
        calc u1 * (u1i * A₁.1 * u1) * u1i
            = (u1 * u1i) * A₁.1 * (u1 * u1i) := by simp only [Matrix.mul_assoc]
          _ = A₁.1 := by rw [hm1, Matrix.one_mul, Matrix.mul_one]
      have hl2 : u2 * (u2i * A₂.1 * u2) * u2i = A₂.1 := by
        have hm2 : u2 * u2i = 1 :=
          congrArg (fun x : G₂ ↦ x.1) (mul_inv_cancel (eH h).2)
        calc u2 * (u2i * A₂.1 * u2) * u2i
            = (u2 * u2i) * A₂.1 * (u2 * u2i) := by simp only [Matrix.mul_assoc]
          _ = A₂.1 := by rw [hm2, Matrix.one_mul, Matrix.mul_one]
      rw [hl1, hl2]
    calc g.1 * blockDiagSymp u1 u2 * blockDiagSymp (u1i * A₁.1 * u1) (u2i * A₂.1 * u2) *
          (blockDiagSymp u1i u2i * (g⁻¹).1)
        = g.1 * (blockDiagSymp u1 u2 * blockDiagSymp (u1i * A₁.1 * u1) (u2i * A₂.1 * u2) *
            blockDiagSymp u1i u2i) * (g⁻¹).1 := by simp only [Matrix.mul_assoc]
      _ = g.1 * blockDiagSymp A₁.1 A₂.1 * (g⁻¹).1 := by rw [hblk]
  have huniq : ∀ {g₁ g₂ : G} {y₁ y₂ : Y}, ψ (g₁, y₁) = ψ (g₂, y₂) →
      ∃ h : H, g₂ = g₁ * h.1 ∧ y₂ = act h⁻¹ y₁ := by
    rintro g₁ g₂ ⟨A₁, A₂⟩ ⟨B₁, B₂⟩ hEq
    have hmat : conjMat g₁ (blockDiagSymp A₁.1 A₂.1) =
        conjMat g₂ (blockDiagSymp B₁.1 B₂.1) := congrArg Subtype.val hEq
    let k : G := g₁⁻¹ * g₂
    have hk_comm : k.1 * blockDiagSymp B₁.1 B₂.1 = blockDiagSymp A₁.1 A₂.1 * k.1 := by
      have hk1 : (k.1 : _root_.Matrix _ _ F) = (g₁⁻¹).1 * g₂.1 := rfl
      have h1 : (g₁⁻¹).1 * g₁.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel g₁)
      have h2 : (g₂⁻¹).1 * g₂.1 = 1 := congrArg (fun x : G ↦ x.1) (inv_mul_cancel g₂)
      dsimp only [conjMat] at hmat
      calc k.1 * blockDiagSymp B₁.1 B₂.1
          = (g₁⁻¹).1 * (g₂.1 * blockDiagSymp B₁.1 B₂.1 * (g₂⁻¹).1) * g₂.1 := by
            rw [hk1]
            calc (g₁⁻¹).1 * g₂.1 * blockDiagSymp B₁.1 B₂.1
                = (g₁⁻¹).1 * g₂.1 * blockDiagSymp B₁.1 B₂.1 * ((g₂⁻¹).1 * g₂.1) := by
                  rw [h2, Matrix.mul_one]
              _ = (g₁⁻¹).1 * (g₂.1 * blockDiagSymp B₁.1 B₂.1 * (g₂⁻¹).1) * g₂.1 := by
                  simp only [Matrix.mul_assoc]
        _ = (g₁⁻¹).1 * (g₁.1 * blockDiagSymp A₁.1 A₂.1 * (g₁⁻¹).1) * g₂.1 := by rw [hmat]
        _ = blockDiagSymp A₁.1 A₂.1 * k.1 := by
            rw [hk1]
            calc (g₁⁻¹).1 * (g₁.1 * blockDiagSymp A₁.1 A₂.1 * (g₁⁻¹).1) * g₂.1
                = ((g₁⁻¹).1 * g₁.1) * blockDiagSymp A₁.1 A₂.1 * ((g₁⁻¹).1 * g₂.1) := by
                  simp only [Matrix.mul_assoc]
              _ = blockDiagSymp A₁.1 A₂.1 * ((g₁⁻¹).1 * g₂.1) := by rw [h1, Matrix.one_mul]
    have hk_aeval : ∀ q : F[X],
        k.1 * Polynomial.aeval (blockDiagSymp B₁.1 B₂.1) q =
          Polynomial.aeval (blockDiagSymp A₁.1 A₂.1) q * k.1 := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, ih₁, ih₂]
      | monomial m c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ihm, Matrix.mul_assoc, hk_comm,
            ← Matrix.mul_assoc]
    have haeval_blk : ∀ (C₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F)
        (C₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F) (q : F[X]),
        Polynomial.aeval (blockDiagSymp C₁ C₂) q =
          blockDiagSymp (Polynomial.aeval C₁ q) (Polynomial.aeval C₂ q) := by
      intro C₁ C₂ q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, ih₁, ih₂]
        ext i j
        obtain ⟨a, rfl⟩ := (sumSympEquiv r₁ r₂).surjective i
        obtain ⟨b, rfl⟩ := (sumSympEquiv r₁ r₂).surjective j
        rcases a with (i₁ | i₁) | (i₂ | i₂) <;> rcases b with (j₁ | j₁) | (j₂ | j₂) <;>
          simp [blockDiagSymp]
      | monomial m c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
        have hpow : (blockDiagSymp C₁ C₂) ^ m = blockDiagSymp (C₁ ^ m) (C₂ ^ m) := by
          induction m with
          | zero => simp [blockDiagSymp_one]
          | succ m ihm => rw [pow_succ, pow_succ, pow_succ, ihm, blockDiagSymp_mul]
        rw [hpow, blockDiagSymp_smul]
    obtain ⟨u, v, huv⟩ := hcop
    have hP1A1 : Polynomial.aeval A₁.1 P₁ = 0 := by
      have h := Matrix.aeval_self_charpoly A₁.1; rwa [A₁.2.2] at h
    have hP2A2 : Polynomial.aeval A₂.1 P₂ = 0 := by
      have h := Matrix.aeval_self_charpoly A₂.1; rwa [A₂.2.2] at h
    have hP1B1 : Polynomial.aeval B₁.1 P₁ = 0 := by
      have h := Matrix.aeval_self_charpoly B₁.1; rwa [B₁.2.2] at h
    have hP2B2 : Polynomial.aeval B₂.1 P₂ = 0 := by
      have h := Matrix.aeval_self_charpoly B₂.1; rwa [B₂.2.2] at h
    have hvP2_A1 : Polynomial.aeval A₁.1 (v * P₂) = 1 := by
      have := congrArg (Polynomial.aeval A₁.1) huv
      simpa [map_add, map_mul, hP1A1] using this
    have hvP2_B1 : Polynomial.aeval B₁.1 (v * P₂) = 1 := by
      have := congrArg (Polynomial.aeval B₁.1) huv
      simpa [map_add, map_mul, hP1B1] using this
    have hvP2_A2 : Polynomial.aeval A₂.1 (v * P₂) = 0 := by rw [map_mul, hP2A2, mul_zero]
    have hvP2_B2 : Polynomial.aeval B₂.1 (v * P₂) = 0 := by rw [map_mul, hP2B2, mul_zero]
    have hk_proj : k.1 * blockDiagSymp (1 : _root_.Matrix (Fin r₁ ⊕ Fin r₁) _ F) 0 =
        blockDiagSymp (1 : _root_.Matrix (Fin r₁ ⊕ Fin r₁) _ F) 0 * k.1 := by
      have := hk_aeval (v * P₂)
      rwa [haeval_blk, haeval_blk, hvP2_B1, hvP2_B2, hvP2_A1, hvP2_A2] at this
    let k1 : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F :=
      Matrix.of fun i j ↦ k.1 (sumSympEquiv r₁ r₂ (Sum.inl i)) (sumSympEquiv r₁ r₂ (Sum.inl j))
    let k2 : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F :=
      Matrix.of fun i j ↦ k.1 (sumSympEquiv r₁ r₂ (Sum.inr i)) (sumSympEquiv r₁ r₂ (Sum.inr j))
    have hk_blk : k.1 = blockDiagSymp k1 k2 := by
      ext i j
      obtain ⟨a, rfl⟩ := (sumSympEquiv r₁ r₂).surjective i
      obtain ⟨b, rfl⟩ := (sumSympEquiv r₁ r₂).surjective j
      have hproj_ij := congrFun (congrFun hk_proj (sumSympEquiv r₁ r₂ a)) (sumSympEquiv r₁ r₂ b)
      simp only [Matrix.mul_apply, ← Equiv.sum_comp (sumSympEquiv r₁ r₂), blockDiagSymp,
        Matrix.submatrix_apply, Equiv.symm_apply_apply] at hproj_ij ⊢
      rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂
      · simp [k1]
      · simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, mul_zero, zero_mul,
          Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte] at hproj_ij
        simpa using hproj_ij.symm
      · simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, mul_zero, zero_mul,
          Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at hproj_ij
        simpa using hproj_ij
      · simp [k2]
    have hk_gsp : IsGSpMatrix r₁ 1 k1 ∧ IsGSpMatrix r₂ 1 k2 := by
      have hk1 : IsGSpMatrix (r₁ + r₂) 1 k.1 := isGSpMatrix_one_iff_mem_symplecticGroup.mpr k.2
      rw [hk_blk] at hk1
      exact isGSpMatrix_blockDiagSymp_iff.mp hk1
    let g1k : G₁ := ⟨k1, isGSpMatrix_one_iff_mem_symplecticGroup.mp hk_gsp.1⟩
    let g2k : G₂ := ⟨k2, isGSpMatrix_one_iff_mem_symplecticGroup.mp hk_gsp.2⟩
    have hk_emb : emb (g1k, g2k) = k := Subtype.ext hk_blk.symm
    let hH : H := ⟨k, ⟨(g1k, g2k), hk_emb⟩⟩
    have heH_h : eH hH = (g1k, g2k) := by
      apply hemb_inj
      have : emb (eH hH) = hH.1 :=
        congrArg Subtype.val ((Equiv.ofInjective emb hemb_inj).apply_symm_apply hH)
      exact this.trans hk_emb.symm
    refine ⟨hH, by dsimp only [hH, k]; rw [mul_inv_cancel_left], ?_⟩
    have hblk_eq : blockDiagSymp (k1 * B₁.1) (k2 * B₂.1) =
        blockDiagSymp (A₁.1 * k1) (A₂.1 * k2) := by
      rw [← blockDiagSymp_mul, ← blockDiagSymp_mul, ← hk_blk, hk_comm]
    have hp := blockDiagSymp_eq_iff.mp hblk_eq
    have he1 : (eH hH⁻¹).1 = g1k⁻¹ := by rw [heH_inv, heH_h]
    have he2 : (eH hH⁻¹).2 = g2k⁻¹ := by rw [heH_inv, heH_h]
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only [act, conjMat]
    · rw [he1, inv_inv]
      have h1 : ((g1k⁻¹).1 : _root_.Matrix _ _ F) * k1 = 1 :=
        congrArg (fun x : G₁ ↦ x.1) (inv_mul_cancel g1k)
      calc B₁.1 = ((g1k⁻¹).1 * k1) * B₁.1 := by rw [h1, Matrix.one_mul]
        _ = (g1k⁻¹).1 * (k1 * B₁.1) := by rw [Matrix.mul_assoc]
        _ = (g1k⁻¹).1 * (A₁.1 * k1) := by rw [hp.1]
        _ = (g1k⁻¹).1 * A₁.1 * g1k.1 := by rw [Matrix.mul_assoc]
    · rw [he2, inv_inv]
      have h2 : ((g2k⁻¹).1 : _root_.Matrix _ _ F) * k2 = 1 :=
        congrArg (fun x : G₂ ↦ x.1) (inv_mul_cancel g2k)
      calc B₂.1 = ((g2k⁻¹).1 * k2) * B₂.1 := by rw [h2, Matrix.one_mul]
        _ = (g2k⁻¹).1 * (k2 * B₂.1) := by rw [Matrix.mul_assoc]
        _ = (g2k⁻¹).1 * (A₂.1 * k2) := by rw [hp.2]
        _ = (g2k⁻¹).1 * A₂.1 * g2k.1 := by rw [Matrix.mul_assoc]
  have hsurj : Function.Surjective ψ := by
    intro ⟨A, hAgsp, hAchar⟩
    let V := Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂) → F
    let ω : V →ₗ[F] V →ₗ[F] F :=
      { toFun := fun x ↦
          { toFun := fun y ↦ dotProduct x (_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ y)
            map_add' := fun y₁ y₂ ↦ by rw [Matrix.mulVec_add, dotProduct_add]
            map_smul' := fun c y ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl }
        map_add' := fun x₁ x₂ ↦ by ext y; exact add_dotProduct x₁ x₂ _
        map_smul' := fun c x ↦ by ext y; exact smul_dotProduct c x _ }
    have halt : ∀ x : V, ω x x = 0 := fun x ↦ by
      change dotProduct x (_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ x) = 0
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.J,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
        zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_mul, ite_mul, one_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
      have hcomm : ∑ i, x (Sum.inr i) * x (Sum.inl i) = ∑ i, x (Sum.inl i) * x (Sum.inr i) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm, neg_add_cancel]
    have hnd : ∀ x : V, (∀ y : V, ω x y = 0) → x = 0 := by
      intro x hx
      have hJx : (_root_.Matrix.J (Fin (r₁ + r₂)) F)ᵀ *ᵥ x = 0 := by
        ext i
        have h := hx (Pi.single i 1)
        change dotProduct x (_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ Pi.single i 1) = 0 at h
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h
        simpa [dotProduct, Pi.single_apply] using h
      have hneg : _root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ x = 0 := by
        rw [Matrix.J_transpose, Matrix.neg_mulVec] at hJx
        exact neg_eq_zero.mp hJx
      calc x = (1 : _root_.Matrix _ _ F) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = ((-_root_.Matrix.J (Fin (r₁ + r₂)) F) * _root_.Matrix.J (Fin (r₁ + r₂)) F) *ᵥ x := by
            rw [Matrix.neg_J_mul_J]
        _ = (-_root_.Matrix.J (Fin (r₁ + r₂)) F) *ᵥ (_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hneg, Matrix.mulVec_zero]
    have hω_adj : ∀ (M : _root_.Matrix (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂))
        (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) F) (x y : V),
        ω (M *ᵥ x) y = ω x (sympAdjoint M *ᵥ y) := by
      intro M x y
      change dotProduct (M *ᵥ x) (_root_.Matrix.J _ F *ᵥ y) =
        dotProduct x (_root_.Matrix.J _ F *ᵥ (sympAdjoint M *ᵥ y))
      have hJ : Mᵀ * _root_.Matrix.J (Fin (r₁ + r₂)) F =
          _root_.Matrix.J (Fin (r₁ + r₂)) F * sympAdjoint M :=
        transpose_mul_J_eq_J_mul_sympAdjoint M
      calc dotProduct (M *ᵥ x) (_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ y)
          = dotProduct (_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ y) (M *ᵥ x) := dotProduct_comm _ _
        _ = dotProduct ((_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ y) ᵥ* M) x :=
            Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (Mᵀ *ᵥ (_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ y)) x := by
            rw [Matrix.mulVec_transpose]
        _ = dotProduct x (Mᵀ *ᵥ (_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ y)) := dotProduct_comm _ _
        _ = dotProduct x ((Mᵀ * _root_.Matrix.J (Fin (r₁ + r₂)) F) *ᵥ y) := by
            rw [Matrix.mulVec_mulVec]
        _ = dotProduct x ((_root_.Matrix.J (Fin (r₁ + r₂)) F * sympAdjoint M) *ᵥ y) := by rw [hJ]
        _ = dotProduct x (_root_.Matrix.J (Fin (r₁ + r₂)) F *ᵥ (sympAdjoint M *ᵥ y)) := by
            rw [← Matrix.mulVec_mulVec]
    let V₁ : Submodule F V := LinearMap.ker (Matrix.toLin' (Polynomial.aeval A P₁))
    let V₂ : Submodule F V := LinearMap.ker (Matrix.toLin' (Polynomial.aeval A P₂))
    obtain ⟨u, v, huv⟩ := hcop
    have hCH : Polynomial.aeval A P₁ * Polynomial.aeval A P₂ = 0 := by
      rw [← map_mul, ← hAchar]
      exact Matrix.aeval_self_charpoly A
    have hbezA : Polynomial.aeval A u * Polynomial.aeval A P₁ +
        Polynomial.aeval A v * Polynomial.aeval A P₂ = 1 := by
      have := congrArg (Polynomial.aeval A) huv
      simpa [map_add, map_mul] using this
    have hV_sup : V₁ ⊔ V₂ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hv1 : (Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ x ∈ V₁ := by
        change Polynomial.aeval A P₁ *ᵥ ((Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ x) = 0
        rw [Matrix.mulVec_mulVec]
        have hcomm_v : Polynomial.aeval A P₁ * (Polynomial.aeval A v * Polynomial.aeval A P₂) =
            Polynomial.aeval A v * (Polynomial.aeval A P₁ * Polynomial.aeval A P₂) := by
          rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1; ring
        rw [hcomm_v, hCH, Matrix.mul_zero, Matrix.zero_mulVec]
      have hv2 : (Polynomial.aeval A u * Polynomial.aeval A P₁) *ᵥ x ∈ V₂ := by
        change Polynomial.aeval A P₂ *ᵥ ((Polynomial.aeval A u * Polynomial.aeval A P₁) *ᵥ x) = 0
        rw [Matrix.mulVec_mulVec]
        have hcomm_u : Polynomial.aeval A P₂ * (Polynomial.aeval A u * Polynomial.aeval A P₁) =
            Polynomial.aeval A u * (Polynomial.aeval A P₁ * Polynomial.aeval A P₂) := by
          rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1; ring
        rw [hcomm_u, hCH, Matrix.mul_zero, Matrix.zero_mulVec]
      have hx_eq : x = (Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ x +
          (Polynomial.aeval A u * Polynomial.aeval A P₁) *ᵥ x := by
        rw [← Matrix.add_mulVec, add_comm (Polynomial.aeval A v * Polynomial.aeval A P₂),
          hbezA, Matrix.one_mulVec]
      rw [hx_eq]
      exact Submodule.add_mem_sup hv1 hv2
    have hV_inf : V₁ ⊓ V₂ = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx1, hx2⟩
      change Polynomial.aeval A P₁ *ᵥ x = 0 at hx1
      change Polynomial.aeval A P₂ *ᵥ x = 0 at hx2
      have : x = (Polynomial.aeval A u * Polynomial.aeval A P₁ +
          Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ x := by
        rw [hbezA, Matrix.one_mulVec]
      rw [this, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hx1, hx2, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
      exact Submodule.zero_mem ⊥
    have horth : ∀ x ∈ V₁, ∀ y ∈ V₂, ω x y = 0 := by
      intro x hx1 y hy2
      change Polynomial.aeval A P₁ *ᵥ x = 0 at hx1
      change Polynomial.aeval A P₂ *ᵥ y = 0 at hy2
      have hy_eq : y = (Polynomial.aeval A u * Polynomial.aeval A P₁) *ᵥ y := by
        have h1 : (Polynomial.aeval A u * Polynomial.aeval A P₁ +
            Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ y = y := by
          rw [hbezA, Matrix.one_mulVec]
        have h2 : (Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ y = 0 := by
          rw [← Matrix.mulVec_mulVec, hy2, Matrix.mulVec_zero]
        rw [Matrix.add_mulVec, h2, add_zero] at h1
        exact h1.symm
      rw [hy_eq, ← sympAdjoint_sympAdjoint (Polynomial.aeval A u * Polynomial.aeval A P₁),
        ← hω_adj, sympAdjoint_mul, sympAdjoint_aeval, sympAdjoint_aeval]
      have hP1star : Polynomial.aeval (sympAdjoint A) P₁ *ᵥ x = 0 := by
        obtain ⟨q, hq⟩ := hself₁
        let uStar : (_root_.Matrix (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂))
            (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) F)ˣ :=
          ⟨sympAdjoint A, γ⁻¹ • A,
            by rw [Matrix.mul_smul, isGSpMatrix_iff_sympAdjoint_mul.mp hAgsp, smul_smul,
                inv_mul_cancel₀ hγ, one_smul],
            by rw [Matrix.smul_mul, hAgsp.mul_sympAdjoint hγ, smul_smul,
                inv_mul_cancel₀ hγ, one_smul]⟩
        have hA_eq_uStar : A = γ • ((uStar⁻¹ : (_root_.Matrix (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂))
            (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) F)ˣ) : _root_.Matrix _ _ F) := by
          change A = γ • (γ⁻¹ • A)
          rw [smul_smul, mul_inv_cancel₀ hγ, one_smul]
        have hraw_eq := aeval_smul_inv_gammaDualRaw γ P₁ uStar
        rw [← hA_eq_uStar] at hraw_eq
        have hraw_x : Polynomial.aeval A (gammaDualRaw γ P₁) *ᵥ x = 0 := by
          rw [hq, mul_comm P₁ q, map_mul, ← Matrix.mulVec_mulVec, hx1, Matrix.mulVec_zero]
        rw [hraw_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at hraw_x
        have h1 := (smul_eq_zero.mp hraw_x).resolve_left (pow_ne_zero P₁.natDegree hγ)
        have hmul_u : (uStar.val ^ P₁.natDegree) *
            (((uStar⁻¹ : _ˣ) : _root_.Matrix _ _ F) ^ P₁.natDegree) = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
            inv_pow, mul_inv_cancel, Units.val_one]
        have h2 := congrArg (fun w ↦ (uStar.val ^ P₁.natDegree) *ᵥ w) h1
        rw [Matrix.mulVec_mulVec, hmul_u, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
        exact h2
      have hcomm_star : Polynomial.aeval (sympAdjoint A) P₁ * Polynomial.aeval (sympAdjoint A) u =
          Polynomial.aeval (sympAdjoint A) u * Polynomial.aeval (sympAdjoint A) P₁ := by
        rw [← map_mul, ← map_mul, mul_comm]
      rw [hcomm_star, ← Matrix.mulVec_mulVec, hP1star, Matrix.mulVec_zero]
      simp [ω]
    let ω₁ : V₁ →ₗ[F] V₁ →ₗ[F] F :=
      { toFun := fun x ↦ (ω x.1).comp V₁.subtype
        map_add' := fun x y ↦ by ext z; simp
        map_smul' := fun c x ↦ by ext z; simp }
    let ω₂ : V₂ →ₗ[F] V₂ →ₗ[F] F :=
      { toFun := fun x ↦ (ω x.1).comp V₂.subtype
        map_add' := fun x y ↦ by ext z; simp
        map_smul' := fun c x ↦ by ext z; simp }
    have hnd₁ : ∀ x : V₁, (∀ y : V₁, ω₁ x y = 0) → x = 0 := by
      intro x hx
      apply Subtype.ext
      apply hnd x.1
      intro z
      have hz : z ∈ V₁ ⊔ V₂ := by rw [hV_sup]; trivial
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      have hxz₁ : ω x.1 z₁ = 0 := hx ⟨z₁, hz₁⟩
      rw [map_add, hxz₁, horth x.1 x.2 z₂ hz₂, add_zero]
    have hnd₂ : ∀ x : V₂, (∀ y : V₂, ω₂ x y = 0) → x = 0 := by
      intro x hx
      apply Subtype.ext
      apply hnd x.1
      intro z
      have hz : z ∈ V₁ ⊔ V₂ := by rw [hV_sup]; trivial
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      have hskew : ω x.1 z₁ = -ω z₁ x.1 := by
        have h0 := halt (z₁ + x.1)
        simp only [map_add, LinearMap.add_apply, halt z₁, halt x.1, zero_add, add_zero] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hxz₂ : ω x.1 z₂ = 0 := hx ⟨z₂, hz₂⟩
      rw [map_add, hskew, horth z₁ hz₁ x.1 x.2, neg_zero, hxz₂, add_zero]
    obtain ⟨m₁, b₁, hdim₁, hb₁⟩ :=
      exists_symplectic_basis_of_alternating ω₁ (fun x ↦ halt x.1) hnd₁
    obtain ⟨m₂, b₂, hdim₂, hb₂⟩ :=
      exists_symplectic_basis_of_alternating ω₂ (fun x ↦ halt x.1) hnd₂
    have hA_V1 : ∀ x ∈ V₁, A *ᵥ x ∈ V₁ := by
      intro x hx
      change Polynomial.aeval A P₁ *ᵥ x = 0 at hx
      change Polynomial.aeval A P₁ *ᵥ (A *ᵥ x) = 0
      rw [Matrix.mulVec_mulVec]
      have hcomm : Polynomial.aeval A P₁ * A = A * Polynomial.aeval A P₁ :=
        calc Polynomial.aeval A P₁ * A
            = Polynomial.aeval A P₁ * Polynomial.aeval A Polynomial.X := by rw [Polynomial.aeval_X]
          _ = Polynomial.aeval A (P₁ * Polynomial.X) := (map_mul _ _ _).symm
          _ = Polynomial.aeval A (Polynomial.X * P₁) := by rw [mul_comm]
          _ = A * Polynomial.aeval A P₁ := by rw [map_mul, Polynomial.aeval_X]
      rw [hcomm, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    have hA_V2 : ∀ x ∈ V₂, A *ᵥ x ∈ V₂ := by
      intro x hx
      change Polynomial.aeval A P₂ *ᵥ x = 0 at hx
      change Polynomial.aeval A P₂ *ᵥ (A *ᵥ x) = 0
      rw [Matrix.mulVec_mulVec]
      have hcomm : Polynomial.aeval A P₂ * A = A * Polynomial.aeval A P₂ :=
        calc Polynomial.aeval A P₂ * A
            = Polynomial.aeval A P₂ * Polynomial.aeval A Polynomial.X := by rw [Polynomial.aeval_X]
          _ = Polynomial.aeval A (P₂ * Polynomial.X) := (map_mul _ _ _).symm
          _ = Polynomial.aeval A (Polynomial.X * P₂) := by rw [mul_comm]
          _ = A * Polynomial.aeval A P₂ := by rw [map_mul, Polynomial.aeval_X]
      rw [hcomm, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    let fA₁ : V₁ →ₗ[F] V₁ :=
      { toFun := fun x ↦ ⟨A *ᵥ x.1, hA_V1 x.1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add A x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul A c x.1) }
    let fA₂ : V₂ →ₗ[F] V₂ :=
      { toFun := fun x ↦ ⟨A *ᵥ x.1, hA_V2 x.1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add A x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul A c x.1) }
    let M₁ : _root_.Matrix (Fin m₁ ⊕ Fin m₁) (Fin m₁ ⊕ Fin m₁) F := LinearMap.toMatrix b₁ b₁ fA₁
    let M₂ : _root_.Matrix (Fin m₂ ⊕ Fin m₂) (Fin m₂ ⊕ Fin m₂) F := LinearMap.toMatrix b₂ b₂ fA₂
    have hM1_P1 : Polynomial.aeval M₁ P₁ = 0 := by
      have hf : Polynomial.aeval fA₁ P₁ = 0 := by
        apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        have hpow : ∀ k : ℕ, ((fA₁ ^ k) ⟨x, hx⟩).1 = A ^ k *ᵥ x := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, ← Matrix.mulVec_mulVec]
            exact congrArg (A *ᵥ ·) ihk
        have hq : ∀ q : F[X], (Polynomial.aeval fA₁ q ⟨x, hx⟩).1 = Polynomial.aeval A q *ᵥ x := by
          intro q
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ ih₁ ih₂ =>
            simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Matrix.add_mulVec, ih₁, ih₂]
          | monomial k c =>
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
              Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
              one_mul, Matrix.smul_mul, Matrix.one_mul, LinearMap.smul_apply, Submodule.coe_smul,
              hpow, Matrix.smul_mulVec]
        rw [hq P₁]; exact hx
      have heq := congrArg (LinearMap.toMatrixAlgEquiv b₁) hf
      rw [← Polynomial.aeval_algHom_apply, map_zero] at heq
      exact heq
    have hM2_P2 : Polynomial.aeval M₂ P₂ = 0 := by
      have hf : Polynomial.aeval fA₂ P₂ = 0 := by
        apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        have hpow : ∀ k : ℕ, ((fA₂ ^ k) ⟨x, hx⟩).1 = A ^ k *ᵥ x := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ', pow_succ', mul_apply_eq_comp, ← Matrix.mulVec_mulVec]
            exact congrArg (A *ᵥ ·) ihk
        have hq : ∀ q : F[X], (Polynomial.aeval fA₂ q ⟨x, hx⟩).1 = Polynomial.aeval A q *ᵥ x := by
          intro q
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ ih₁ ih₂ =>
            simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Matrix.add_mulVec, ih₁, ih₂]
          | monomial k c =>
            rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
              Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
              one_mul, Matrix.smul_mul, Matrix.one_mul, LinearMap.smul_apply, Submodule.coe_smul,
              hpow, Matrix.smul_mulVec]
        rw [hq P₂]; exact hx
      have heq := congrArg (LinearMap.toMatrixAlgEquiv b₂) hf
      rw [← Polynomial.aeval_algHom_apply, map_zero] at heq
      exact heq
    let bComb : Module.Basis ((Fin m₁ ⊕ Fin m₁) ⊕ (Fin m₂ ⊕ Fin m₂)) F V :=
      (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl V₁ V₂ (IsCompl.of_eq hV_inf hV_sup))
    have hbComb_inl : ∀ i, bComb (Sum.inl i) = (b₁ i : V) := fun i ↦ by
      simp [bComb]
    have hbComb_inr : ∀ i, bComb (Sum.inr i) = (b₂ i : V) := fun i ↦ by
      simp [bComb]
    have htoMat_A : LinearMap.toMatrix bComb bComb (Matrix.toLin' A) =
        Matrix.fromBlocks M₁ 0 0 M₂ := by
      have h1 : ∀ j₁, Matrix.toLin' A (bComb (Sum.inl j₁)) =
          ∑ i, M₁ i j₁ • bComb (Sum.inl i) := fun j₁ ↦ by
        simp only [hbComb_inl, Matrix.toLin'_apply]
        have hrep : fA₁ (b₁ j₁) = ∑ i, M₁ i j₁ • b₁ i := by
          conv_lhs => rw [← b₁.sum_repr (fA₁ (b₁ j₁))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [M₁, LinearMap.toMatrix_apply]
        simpa [fA₁, Submodule.coe_sum] using congrArg Subtype.val hrep
      have h2 : ∀ j₂, Matrix.toLin' A (bComb (Sum.inr j₂)) =
          ∑ i, M₂ i j₂ • bComb (Sum.inr i) := fun j₂ ↦ by
        simp only [hbComb_inr, Matrix.toLin'_apply]
        have hrep : fA₂ (b₂ j₂) = ∑ i, M₂ i j₂ • b₂ i := by
          conv_lhs => rw [← b₂.sum_repr (fA₂ (b₂ j₂))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [M₂, LinearMap.toMatrix_apply]
        simpa [fA₂, Submodule.coe_sum] using congrArg Subtype.val hrep
      ext (i₁ | i₂) (j₁ | j₂)
      · rw [LinearMap.toMatrix_apply, h1 j₁, map_sum, Finset.sum_apply']
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [LinearMap.toMatrix_apply, h2 j₂, map_sum, Finset.sum_apply']
        simp
      · rw [LinearMap.toMatrix_apply, h1 j₁, map_sum, Finset.sum_apply']
        simp
      · rw [LinearMap.toMatrix_apply, h2 j₂, map_sum, Finset.sum_apply']
        rw [Finset.sum_eq_single i₂]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hchar_prod : M₁.charpoly * M₂.charpoly = P₁ * P₂ := by
      have hstd : LinearMap.toMatrix (Pi.basisFun F _) (Pi.basisFun F _) (Matrix.toLin' A) = A := by
        ext i j; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      have h1 : (Matrix.fromBlocks M₁ 0 0 M₂).charpoly = A.charpoly := by
        rw [← htoMat_A, LinearMap.charpoly_toMatrix,
          ← LinearMap.charpoly_toMatrix (Matrix.toLin' A) (Pi.basisFun F _), hstd]
      rw [← Matrix.charpoly_fromBlocks_zero₁₂, h1, hAchar]
    have hcop_M1_P2 : IsCoprime M₁.charpoly P₂ := by
      refine isCoprime_of_irreducible_dvd (fun ⟨h1, _⟩ ↦ (Matrix.charpoly_monic M₁).ne_zero h1)
        fun p hp hpM1 hpP2 ↦ ?_
      obtain ⟨a, ha⟩ := irreducible_dvd_of_dvd_charpoly_of_aeval_eq_zero hM1_P1 hp hpM1
      obtain ⟨b, hb⟩ := hpP2
      exact hp.not_isUnit (isUnit_of_dvd_one ⟨u * a + v * b, by rw [← huv, ha, hb]; ring⟩)
    have hcop_M2_P1 : IsCoprime M₂.charpoly P₁ := by
      refine isCoprime_of_irreducible_dvd (fun ⟨h1, _⟩ ↦ (Matrix.charpoly_monic M₂).ne_zero h1)
        fun p hp hpM2 hpP1 ↦ ?_
      obtain ⟨a, ha⟩ := hpP1
      obtain ⟨b, hb⟩ := irreducible_dvd_of_dvd_charpoly_of_aeval_eq_zero hM2_P2 hp hpM2
      exact hp.not_isUnit (isUnit_of_dvd_one ⟨u * a + v * b, by rw [← huv, ha, hb]; ring⟩)
    have hM1_dvd : M₁.charpoly ∣ P₁ :=
      hcop_M1_P2.dvd_of_dvd_mul_right ⟨M₂.charpoly, hchar_prod.symm⟩
    have hM2_dvd : M₂.charpoly ∣ P₂ :=
      hcop_M2_P1.dvd_of_dvd_mul_left
        ⟨M₁.charpoly, by rw [mul_comm M₂.charpoly]; exact hchar_prod.symm⟩
    have hM1_eq : M₁.charpoly = P₁ := by
      obtain ⟨q₁, hq₁⟩ := hM1_dvd
      obtain ⟨q₂, hq₂⟩ := hM2_dvd
      have hq12 : q₁ * q₂ = 1 := by
        have hmul : (M₁.charpoly * M₂.charpoly) * (q₁ * q₂) =
            (M₁.charpoly * M₂.charpoly) * 1 := by
          calc (M₁.charpoly * M₂.charpoly) * (q₁ * q₂)
              = (M₁.charpoly * q₁) * (M₂.charpoly * q₂) := by ring
            _ = P₁ * P₂ := by rw [← hq₁, ← hq₂]
            _ = (M₁.charpoly * M₂.charpoly) * 1 := by rw [hchar_prod, mul_one]
        exact mul_left_cancel₀ (mul_ne_zero (Matrix.charpoly_monic M₁).ne_zero
          (Matrix.charpoly_monic M₂).ne_zero) hmul
      have hq1_mon : q₁.Monic :=
        (Matrix.charpoly_monic M₁).of_mul_monic_left (by rw [← hq₁]; exact hmon₁)
      have hq1_u : IsUnit q₁ := isUnit_iff_exists_inv.mpr ⟨q₂, hq12⟩
      have hq1_1 : q₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq1_mon
        (Polynomial.natDegree_eq_zero_of_isUnit hq1_u)
      rw [hq₁, hq1_1, mul_one]
    have hM2_eq : M₂.charpoly = P₂ := by
      rw [hM1_eq] at hchar_prod
      exact mul_left_cancel₀ hmon₁.ne_zero hchar_prod
    have hm1_eq : m₁ = r₁ := by
      have h1 : M₁.charpoly.natDegree = 2 * m₁ := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin]; omega
      rw [hM1_eq, hdeg₁] at h1; omega
    have hm2_eq : m₂ = r₂ := by
      have h2 : M₂.charpoly.natDegree = 2 * m₂ := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin]; omega
      rw [hM2_eq, hdeg₂] at h2; omega
    -- Reindex `b₁, b₂` to `r₁, r₂` without dependent `subst`!
    let e1 : Fin m₁ ⊕ Fin m₁ ≃ Fin r₁ ⊕ Fin r₁ := Equiv.sumCongr (finCongr hm1_eq) (finCongr hm1_eq)
    let e2 : Fin m₂ ⊕ Fin m₂ ≃ Fin r₂ ⊕ Fin r₂ := Equiv.sumCongr (finCongr hm2_eq) (finCongr hm2_eq)
    let b₁' : Module.Basis (Fin r₁ ⊕ Fin r₁) F V₁ := b₁.reindex e1
    let b₂' : Module.Basis (Fin r₂ ⊕ Fin r₂) F V₂ := b₂.reindex e2
    let M₁' : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F := LinearMap.toMatrix b₁' b₁' fA₁
    let M₂' : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F := LinearMap.toMatrix b₂' b₂' fA₂
    have hM1'_char : M₁'.charpoly = P₁ := by
      rw [LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix fA₁ b₁, hM1_eq]
    have hM2'_char : M₂'.charpoly = P₂ := by
      rw [LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix fA₂ b₂, hM2_eq]
    have hb₁' : ∀ i j, ω₁ (b₁' i) (b₁' j) = _root_.Matrix.J (Fin r₁) F i j := by
      intro i j
      simp only [b₁', Module.Basis.reindex_apply, hb₁]
      rcases i with i | i <;> rcases j with j | j <;> simp [e1, Matrix.J, Matrix.one_apply]
    have hb₂' : ∀ i j, ω₂ (b₂' i) (b₂' j) = _root_.Matrix.J (Fin r₂) F i j := by
      intro i j
      simp only [b₂', Module.Basis.reindex_apply, hb₂]
      rcases i with i | i <;> rcases j with j | j <;> simp [e2, Matrix.J, Matrix.one_apply]
    let bComb' : Module.Basis ((Fin r₁ ⊕ Fin r₁) ⊕ (Fin r₂ ⊕ Fin r₂)) F V :=
      (b₁'.prod b₂').map (Submodule.prodEquivOfIsCompl V₁ V₂ (IsCompl.of_eq hV_inf hV_sup))
    have hbComb'_inl : ∀ i, bComb' (Sum.inl i) = (b₁' i : V) := fun i ↦ by
      simp [bComb']
    have hbComb'_inr : ∀ i, bComb' (Sum.inr i) = (b₂' i : V) := fun i ↦ by
      simp [bComb']
    have htoMat_A' : LinearMap.toMatrix bComb' bComb' (Matrix.toLin' A) =
        Matrix.fromBlocks M₁' 0 0 M₂' := by
      have h1 : ∀ j₁, Matrix.toLin' A (bComb' (Sum.inl j₁)) =
          ∑ i, M₁' i j₁ • bComb' (Sum.inl i) := fun j₁ ↦ by
        simp only [hbComb'_inl, Matrix.toLin'_apply]
        have hrep : fA₁ (b₁' j₁) = ∑ i, M₁' i j₁ • b₁' i := by
          conv_lhs => rw [← b₁'.sum_repr (fA₁ (b₁' j₁))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [M₁', LinearMap.toMatrix_apply]
        simpa [fA₁, Submodule.coe_sum] using congrArg Subtype.val hrep
      have h2 : ∀ j₂, Matrix.toLin' A (bComb' (Sum.inr j₂)) =
          ∑ i, M₂' i j₂ • bComb' (Sum.inr i) := fun j₂ ↦ by
        simp only [hbComb'_inr, Matrix.toLin'_apply]
        have hrep : fA₂ (b₂' j₂) = ∑ i, M₂' i j₂ • b₂' i := by
          conv_lhs => rw [← b₂'.sum_repr (fA₂ (b₂' j₂))]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [M₂', LinearMap.toMatrix_apply]
        simpa [fA₂, Submodule.coe_sum] using congrArg Subtype.val hrep
      ext (i₁ | i₂) (j₁ | j₂)
      · rw [LinearMap.toMatrix_apply, h1 j₁, map_sum, Finset.sum_apply']
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [LinearMap.toMatrix_apply, h2 j₂, map_sum, Finset.sum_apply']
        simp
      · rw [LinearMap.toMatrix_apply, h1 j₁, map_sum, Finset.sum_apply']
        simp
      · rw [LinearMap.toMatrix_apply, h2 j₂, map_sum, Finset.sum_apply']
        rw [Finset.sum_eq_single i₂]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
    let P : _root_.Matrix (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂))
        (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) F :=
      Matrix.of fun i j ↦ bComb' ((sumSympEquiv r₁ r₂).symm j) i
    have hP_symp : P ∈ symplecticGroup (Fin (r₁ + r₂)) F := by
      rw [SymplecticGroup.mem_iff']
      ext i j
      obtain ⟨a, rfl⟩ := (sumSympEquiv r₁ r₂).surjective i
      obtain ⟨b, rfl⟩ := (sumSympEquiv r₁ r₂).surjective j
      have hmul : (Pᵀ * _root_.Matrix.J (Fin (r₁ + r₂)) F * P)
          (sumSympEquiv r₁ r₂ a) (sumSympEquiv r₁ r₂ b) =
          ω (bComb' a) (bComb' b) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply,
          Equiv.symm_apply_apply, ω, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hmul, ← blockDiagSymp_J r₁ r₂, blockDiagSymp, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases a with a₁ | a₂ <;> rcases b with b₁_i | b₂_i
      · rw [hbComb'_inl, hbComb'_inl, Matrix.fromBlocks_apply₁₁]; exact hb₁' a₁ b₁_i
      · rw [hbComb'_inl, hbComb'_inr]
        simpa using horth (b₁' a₁).1 (b₁' a₁).2 (b₂' b₂_i).1 (b₂' b₂_i).2
      · rw [hbComb'_inr, hbComb'_inl]
        have hskew : ω (b₂' a₂).1 (b₁' b₁_i).1 = -ω (b₁' b₁_i).1 (b₂' a₂).1 := by
          have h0 := halt ((b₁' b₁_i).1 + (b₂' a₂).1)
          simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h0
          exact eq_neg_of_add_eq_zero_left h0
        simpa [hskew] using horth (b₁' b₁_i).1 (b₁' b₁_i).2 (b₂' a₂).1 (b₂' a₂).2
      · rw [hbComb'_inr, hbComb'_inr, Matrix.fromBlocks_apply₂₂]; exact hb₂' a₂ b₂_i
    let gP : G := ⟨P, hP_symp⟩
    have hAP : A * P = P * blockDiagSymp M₁' M₂' := by
      have hcol : ∀ j, (A * P)ᵀ j = (P * blockDiagSymp M₁' M₂')ᵀ j := by
        intro j
        obtain ⟨b, rfl⟩ := (sumSympEquiv r₁ r₂).surjective j
        ext i
        have hlhs : (A * P) i (sumSympEquiv r₁ r₂ b) = (Matrix.toLin' A (bComb' b)) i := by
          simp [Matrix.mul_apply, P, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
        have hrhs : (P * blockDiagSymp M₁' M₂') i (sumSympEquiv r₁ r₂ b) =
            (∑ c, (Matrix.fromBlocks M₁' 0 0 M₂') c b • bComb' c) i := by
          rw [Matrix.mul_apply, ← Equiv.sum_comp (sumSympEquiv r₁ r₂)]
          dsimp only [V] at *
          rw [Finset.sum_apply]
          simp only [P, blockDiagSymp, Matrix.of_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
        have hlin : Matrix.toLin' A (bComb' b) =
            ∑ c, (Matrix.fromBlocks M₁' 0 0 M₂') c b • bComb' c := by
          rw [← htoMat_A']
          conv_lhs => rw [← bComb'.sum_repr (Matrix.toLin' A (bComb' b))]
          refine Finset.sum_congr rfl fun c _ ↦ by rw [LinearMap.toMatrix_apply]
        simpa [hlhs, hrhs] using congrFun hlin i
      ext i j
      exact congrFun (hcol j) i
    have hA_eq : A = conjMat gP (blockDiagSymp M₁' M₂') := by
      dsimp only [conjMat, gP]
      have h1 : P * ((gP⁻¹).1 : _root_.Matrix _ _ F) = 1 :=
        congrArg (fun x : G ↦ x.1) (mul_inv_cancel gP)
      calc A = A * (P * (gP⁻¹).1) := by rw [h1, Matrix.mul_one]
        _ = (A * P) * (gP⁻¹).1 := by rw [Matrix.mul_assoc]
        _ = P * blockDiagSymp M₁' M₂' * (gP⁻¹).1 := by rw [hAP]
    have hM_gsp : IsGSpMatrix r₁ γ M₁' ∧ IsGSpMatrix r₂ γ M₂' := by
      have hblk : blockDiagSymp M₁' M₂' = conjMat gP⁻¹ A := by
        dsimp only [conjMat]
        have h1 : ((gP⁻¹).1 : _root_.Matrix _ _ F) * P = 1 :=
          congrArg (fun x : G ↦ x.1) (inv_mul_cancel gP)
        have h2 : ((gP⁻¹)⁻¹ : G).1 = P := congrArg (fun x : G ↦ x.1) (inv_inv gP)
        rw [h2, hA_eq]
        dsimp only [conjMat, gP]
        calc blockDiagSymp M₁' M₂'
            = ((gP⁻¹).1 * P) * blockDiagSymp M₁' M₂' * ((gP⁻¹).1 * P) := by
              rw [h1, Matrix.one_mul, Matrix.mul_one]
          _ = (gP⁻¹).1 * (P * blockDiagSymp M₁' M₂' * (gP⁻¹).1) * P := by
              simp only [Matrix.mul_assoc]
      exact isGSpMatrix_blockDiagSymp_iff.mp (hblk ▸ hconj_gsp gP⁻¹ hAgsp)
    exact ⟨(gP, ⟨M₁', hM_gsp.1, hM1'_char⟩, ⟨M₂', hM_gsp.2, hM2'_char⟩), Subtype.ext hA_eq.symm⟩
  have hmain := natCard_mul_eq_of_free_orbit_fibers H act ψ hsurj hinv huniq
  rwa [hH_card, Nat.card_prod] at hmain

end PrimarySplitting

end PaperLib.Matrix
