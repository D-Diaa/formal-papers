module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.KempfOptimalFlag
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BlockLinearGIT
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots

/-!
# Integral Levi Semi-Invariant Polynomials on Minimal-Weight Plücker Slices

Given a Kempf optimal parabolic block decomposition of `V₁ ⊗ V₂` together with a Levi-semistable
minimal-weight Plücker slice `ω₀`, this module constructs the twisted representation `leviSliceRep`
of `(∏ GL_{n_i}) × (∏ GL_{m_j}) × GL_1` on `S₀ ⊕ K` and applies characteristic-zero block-linear
GIT (`BlockLinearGIT.exists_int_invariant_poly_of_semistable`) to descend an integral-coefficient
Levi semi-invariant polynomial `f ∈ ℤ[X₁, ..., X_{M₀}]` of positive homogeneous degree `e * q`
that does not vanish at `ω₀`.

## Main declarations

* `TauCeti.AlgebraicGeometry.KempfFlag.exists_levi_semiinvariant_poly`: existence of a nonzero
  `ℤ`-coefficient semi-invariant polynomial of positive degree for a Levi-semistable minimal-weight
  Plücker slice.
-/

@[expose] public section

open scoped BigOperators Matrix
open Matrix

namespace TauCeti.AlgebraicGeometry.KempfFlag

universe u

noncomputable section

private def leviBlockSizes {a b : ℕ} (n : Fin a → ℕ) (m : Fin b → ℕ) : Fin (a + b + 1) → ℕ :=
  fun k ↦ if h1 : k.1 < a then n ⟨k.1, h1⟩
    else if h2 : k.1 < a + b then m ⟨k.1 - a, by omega⟩
    else 1

private def leviIdxA {a b : ℕ} (i : Fin a) : Fin (a + b + 1) := ⟨i.1, by omega⟩

private def leviIdxB {a b : ℕ} (j : Fin b) : Fin (a + b + 1) := ⟨a + j.1, by omega⟩

private def leviIdxT (a b : ℕ) : Fin (a + b + 1) := ⟨a + b, by omega⟩

private lemma leviBlockSizes_idxA {a b : ℕ} (n : Fin a → ℕ) (m : Fin b → ℕ) (i : Fin a) :
    leviBlockSizes n m (leviIdxA (b := b) i) = n i := by
  simp [leviBlockSizes, leviIdxA, i.2]

private lemma leviBlockSizes_idxB {a b : ℕ} (n : Fin a → ℕ) (m : Fin b → ℕ) (j : Fin b) :
    leviBlockSizes n m (leviIdxB (a := a) j) = m j := by
  have h1 : ¬ (a + j.1 < a) := by omega
  have h2 : a + j.1 < a + b := by omega
  simp [leviBlockSizes, leviIdxB, h1, h2]

private lemma leviBlockSizes_idxT {a b : ℕ} (n : Fin a → ℕ) (m : Fin b → ℕ) :
    leviBlockSizes n m (leviIdxT a b) = 1 := by
  have h1 : ¬ (a + b < a) := by omega
  simp [leviBlockSizes, leviIdxT, h1]

private def glCongr {R : Type*} [CommRing R] {p q : ℕ} (h : p = q) :
    GL (Fin p) R ≃* GL (Fin q) R :=
  { toFun := fun g ↦ h ▸ g
    invFun := fun g ↦ h.symm ▸ g
    left_inv := fun _ ↦ by subst h; rfl
    right_inv := fun _ ↦ by subst h; rfl
    map_mul' := fun _ _ ↦ by subst h; rfl }

private lemma glCongr_val {R : Type*} [CommRing R] {p q : ℕ} (h : p = q)
    (g : GL (Fin p) R) (x y : Fin q) :
    (glCongr h g).val x y = g.val (finCongr h.symm x) (finCongr h.symm y) := by
  subst h; rfl

private lemma glCongr_det {R : Type*} [CommRing R] {p q : ℕ} (h : p = q)
    (g : GL (Fin p) R) :
    Matrix.GeneralLinearGroup.det (glCongr h g) = Matrix.GeneralLinearGroup.det g := by
  subst h; rfl

private lemma glCongr_one {R : Type*} [CommRing R] {p q : ℕ} (h : p = q) :
    glCongr h (1 : GL (Fin p) R) = 1 := by
  subst h; rfl

private lemma glCongr_rfl {R : Type*} [CommRing R] {p : ℕ} (g : GL (Fin p) R) :
    glCongr rfl g = g := rfl

private lemma glCongr_trans {R : Type*} [CommRing R] {p q r : ℕ} (h₁ : p = q) (h₂ : q = r)
    (g : GL (Fin p) R) :
    glCongr h₂ (glCongr h₁ g) = glCongr (h₁.trans h₂) g := by
  subst h₁; subst h₂; rfl

private lemma glCongr_congr_idx {R : Type*} [CommRing R] {b : ℕ} {m : Fin b → ℕ}
    (h₂ : ∀ j : Fin b, GL (Fin (m j)) R) {j₁ j₂ : Fin b} (hj : j₁ = j₂) (hsz : m j₁ = m j₂) :
    glCongr hsz (h₂ j₁) = h₂ j₂ := by
  subst hj; rfl

private lemma glCongr_glDiagonal {R : Type*} [CommRing R] {p q : ℕ} (h : p = q)
    (t : Fin p → Rˣ) :
    glCongr h (glDiagonal t) = glDiagonal (fun x ↦ t (finCongr h.symm x)) := by
  subst h; rfl

private def leviUnpackA {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (g : ∀ k : Fin (a + b + 1), GL (Fin (leviBlockSizes n m k)) R) (i : Fin a) :
    GL (Fin (n i)) R :=
  glCongr (leviBlockSizes_idxA n m i) (g (leviIdxA i))

private def leviUnpackB {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (g : ∀ k : Fin (a + b + 1), GL (Fin (leviBlockSizes n m k)) R) (j : Fin b) :
    GL (Fin (m j)) R :=
  glCongr (leviBlockSizes_idxB n m j) (g (leviIdxB j))

private def leviUnpackT {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (g : ∀ k : Fin (a + b + 1), GL (Fin (leviBlockSizes n m k)) R) : Rˣ :=
  Matrix.GeneralLinearGroup.det (glCongr (leviBlockSizes_idxT n m) (g (leviIdxT a b)))

private lemma leviUnpackT_val {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (g : ∀ k : Fin (a + b + 1), GL (Fin (leviBlockSizes n m k)) R) :
    (leviUnpackT g : R) =
      (g (leviIdxT a b)).val (finCongr (leviBlockSizes_idxT n m).symm 0)
        (finCongr (leviBlockSizes_idxT n m).symm 0) := by
  have h1 : (leviUnpackT g : R) = (glCongr (leviBlockSizes_idxT n m) (g (leviIdxT a b))).val.det :=
    rfl
  rw [h1, Matrix.det_fin_one, glCongr_val]

private def leviPack {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (h₁ : ∀ i : Fin a, GL (Fin (n i)) R) (h₂ : ∀ j : Fin b, GL (Fin (m j)) R) (t : Rˣ) :
    ∀ k : Fin (a + b + 1), GL (Fin (leviBlockSizes n m k)) R :=
  fun k ↦
    if h1 : k.1 < a then
      glCongr (by simp [leviBlockSizes, h1]) (h₁ ⟨k.1, h1⟩)
    else if h2 : k.1 < a + b then
      glCongr (by simp [leviBlockSizes, h1, h2]) (h₂ ⟨k.1 - a, by omega⟩)
    else
      glCongr (by simp [leviBlockSizes, h1, h2]) (glDiagonal (fun _ : Fin 1 ↦ t))

private lemma leviUnpackA_pack {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ}
    {m : Fin b → ℕ} (h₁ : ∀ i, GL (Fin (n i)) R) (h₂ : ∀ j, GL (Fin (m j)) R) (t : Rˣ)
    (i : Fin a) :
    leviUnpackA (leviPack h₁ h₂ t) i = h₁ i := by
  have h1 : (leviIdxA (b := b) i).1 < a := i.2
  simp only [leviUnpackA, leviPack, h1, ↓reduceDIte]
  rw [glCongr_trans]
  exact glCongr_congr_idx h₁ (Fin.ext rfl) _

private lemma leviUnpackB_pack {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ}
    {m : Fin b → ℕ} (h₁ : ∀ i, GL (Fin (n i)) R) (h₂ : ∀ j, GL (Fin (m j)) R) (t : Rˣ)
    (j : Fin b) :
    leviUnpackB (leviPack h₁ h₂ t) j = h₂ j := by
  have h1 : ¬ ((leviIdxB (a := a) j).1 < a) := by dsimp [leviIdxB]; omega
  have h2 : (leviIdxB (a := a) j).1 < a + b := by dsimp [leviIdxB]; omega
  simp only [leviUnpackB, leviPack, h1, h2, ↓reduceDIte]
  rw [glCongr_trans]
  exact glCongr_congr_idx h₂ (Fin.ext (by dsimp [leviIdxB]; omega)) _

private lemma leviUnpackT_pack {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ}
    {m : Fin b → ℕ} (h₁ : ∀ i, GL (Fin (n i)) R) (h₂ : ∀ j, GL (Fin (m j)) R) (t : Rˣ) :
    leviUnpackT (leviPack h₁ h₂ t) = t := by
  have h1 : ¬ ((leviIdxT a b).1 < a) := by dsimp [leviIdxT]; omega
  have h2 : ¬ ((leviIdxT a b).1 < a + b) := by dsimp [leviIdxT]; omega
  simp only [leviUnpackT, leviPack, h1, h2, ↓reduceDIte]
  rw [glCongr_trans, glCongr_rfl]
  apply Units.ext
  change (glDiagonal (fun _ : Fin 1 ↦ t)).val.det = (t : R)
  rw [glDiagonal_val, Matrix.det_fin_one, Matrix.diagonal_apply_eq]

private lemma compoundMatrix_blockDiag_eq_zero_of_ne_weight {R : Type*} [CommRing R]
    {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ)
    (M₁ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) R)
    (M₂ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) R)
    {I J : PluckerIdx (r₁ * r₂) s}
    (hne : pluckerWeight (blockWeight hn α) (blockWeight hm β) I ≠
      pluckerWeight (blockWeight hn α) (blockWeight hm β) J) :
    compoundMatrix s (kronMatrix (blockDiagMat hn M₁) (blockDiagMat hm M₂)) I J = 0 := by
  by_contra h0
  have htri1 : ∀ (γ : Fin a → ℤ),
      isWeightUpperTriangular (blockWeight hn γ) (blockDiagMat hn M₁) := fun γ p q hpq ↦ by
    have hidx : ((blockEquiv n hn).symm p).1 = ((blockEquiv n hn).symm q).1 := by
      by_contra hne_b
      apply hpq
      change Matrix.blockDiagonal' M₁ ((blockEquiv n hn).symm p) ((blockEquiv n hn).symm q) = 0
      simp [Matrix.blockDiagonal'_apply, hne_b]
    change γ ((blockEquiv n hn).symm q).1 ≤ γ ((blockEquiv n hn).symm p).1
    rw [hidx]
  have htri2 : ∀ (γ : Fin b → ℤ),
      isWeightUpperTriangular (blockWeight hm γ) (blockDiagMat hm M₂) := fun γ p q hpq ↦ by
    have hidx : ((blockEquiv m hm).symm p).1 = ((blockEquiv m hm).symm q).1 := by
      by_contra hne_b
      apply hpq
      change Matrix.blockDiagonal' M₂ ((blockEquiv m hm).symm p) ((blockEquiv m hm).symm q) = 0
      simp [Matrix.blockDiagonal'_apply, hne_b]
    change γ ((blockEquiv m hm).symm q).1 ≤ γ ((blockEquiv m hm).symm p).1
    rw [hidx]
  have hle1 := (compoundMatrix_kron_weightUpperTriangular (htri1 α) (htri2 β) I J).1 h0
  have hle2 := (compoundMatrix_kron_weightUpperTriangular (htri1 (-α)) (htri2 (-β)) I J).1 h0
  have hneg : ∀ K : PluckerIdx (r₁ * r₂) s,
      pluckerWeight (blockWeight hn (-α)) (blockWeight hm (-β)) K =
        -pluckerWeight (blockWeight hn α) (blockWeight hm β) K := fun K ↦ by
    change ∑ l : Fin s,
        (-α ((blockEquiv n hn).symm (finProdFinEquiv.symm (K.emb l)).1).1 +
          -β ((blockEquiv m hm).symm (finProdFinEquiv.symm (K.emb l)).2).1) =
      -(∑ l : Fin s,
        (α ((blockEquiv n hn).symm (finProdFinEquiv.symm (K.emb l)).1).1 +
          β ((blockEquiv m hm).symm (finProdFinEquiv.symm (K.emb l)).2).1))
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg I, hneg J] at hle2
  exact hne (by omega)

private def leviBlockEquiv {a b : ℕ} (n : Fin a → ℕ) (m : Fin b → ℕ) :
    ((Σ i : Fin a, Fin (n i)) ⊕ (Σ j : Fin b, Fin (m j))) ⊕ Unit ≃
      Σ k : Fin (a + b + 1), Fin (leviBlockSizes n m k) where
  toFun := fun u ↦ match u with
    | Sum.inl (Sum.inl ⟨i, x⟩) => ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩
    | Sum.inl (Sum.inr ⟨j, y⟩) => ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩
    | Sum.inr () => ⟨leviIdxT a b, finCongr (leviBlockSizes_idxT n m).symm 0⟩
  invFun := fun ⟨k, z⟩ ↦
    if h1 : k.1 < a then
      Sum.inl (Sum.inl ⟨⟨k.1, h1⟩, finCongr (by simp [leviBlockSizes, h1]) z⟩)
    else if h2 : k.1 < a + b then
      Sum.inl (Sum.inr ⟨⟨k.1 - a, by omega⟩, finCongr (by simp [leviBlockSizes, h1, h2]) z⟩)
    else
      Sum.inr ()
  left_inv := fun u ↦ by
    rcases u with (⟨i, x⟩ | ⟨j, y⟩) | ⟨⟩
    · simp only [leviIdxA, i.2, ↓reduceDIte]
      refine congrArg (Sum.inl ∘ Sum.inl) (Sigma.ext (Fin.ext rfl) ?_)
      rw [Fin.heq_ext_iff rfl]; rfl
    · have h1 : ¬ (a + j.1 < a) := by omega
      have h2 : a + j.1 < a + b := by omega
      simp only [leviIdxB, h1, h2, ↓reduceDIte]
      have hj : (⟨a + j.1 - a, by omega⟩ : Fin b) = j :=
        Fin.ext (Nat.add_sub_cancel_left a j.1)
      refine congrArg (Sum.inl ∘ Sum.inr) (Sigma.ext hj ?_)
      rw [Fin.heq_ext_iff (congrArg m hj)]; rfl
    · have h1 : ¬ (a + b < a) := by omega
      simp [leviIdxT, h1]
  right_inv := fun ⟨k, z⟩ ↦ by
    by_cases h1 : k.1 < a
    · simp only [h1, ↓reduceDIte]
      have hk : leviIdxA (b := b) ⟨k.1, h1⟩ = k := Fin.ext rfl
      refine Sigma.ext hk ?_
      rw [Fin.heq_ext_iff (congrArg (leviBlockSizes n m) hk)]
      simp
    · by_cases h2 : k.1 < a + b
      · simp only [h1, h2, ↓reduceDIte]
        have hk : leviIdxB (a := a) ⟨k.1 - a, by omega⟩ = k :=
          Fin.ext (by dsimp [leviIdxB]; omega)
        refine Sigma.ext hk ?_
        rw [Fin.heq_ext_iff (congrArg (leviBlockSizes n m) hk)]
        simp
      · simp only [h1, h2, ↓reduceDIte]
        have hk : leviIdxT a b = k := Fin.ext (by dsimp [leviIdxT]; omega)
        refine Sigma.ext hk ?_
        rw [Fin.heq_ext_iff (congrArg (leviBlockSizes n m) hk)]
        have hsz : leviBlockSizes n m k = 1 := by simp [leviBlockSizes, h1, h2]
        have hz0 : z.1 = 0 := by omega
        simp [hz0]

private lemma sum_leviBlock_fn {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    {M : Type*} [AddCommMonoid M]
    (f : (Σ k : Fin (a + b + 1), Fin (leviBlockSizes n m k)) → M) :
    (∑ s : Σ k : Fin (a + b + 1), Fin (leviBlockSizes n m k), f s) =
      (∑ i : Fin a, ∑ x : Fin (n i),
        f ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩) +
      (∑ j : Fin b, ∑ y : Fin (m j),
        f ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩) +
      f ⟨leviIdxT a b, finCongr (leviBlockSizes_idxT n m).symm 0⟩ := by
  let e := leviBlockEquiv n m
  rw [← Fintype.sum_equiv e (fun u ↦ f (e u)) f (fun _ ↦ rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, e, leviBlockEquiv,
    Equiv.coe_fn_mk]

private lemma prod_leviBlock_fn {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    {M : Type*} [CommMonoid M]
    (f : (Σ k : Fin (a + b + 1), Fin (leviBlockSizes n m k)) → M) :
    (∏ s : Σ k : Fin (a + b + 1), Fin (leviBlockSizes n m k), f s) =
      (∏ i : Fin a, ∏ x : Fin (n i),
        f ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩) *
      (∏ j : Fin b, ∏ y : Fin (m j),
        f ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩) *
      f ⟨leviIdxT a b, finCongr (leviBlockSizes_idxT n m).symm 0⟩ := by
  let e := leviBlockEquiv n m
  rw [← Fintype.prod_equiv e (fun u ↦ f (e u)) f (fun _ ↦ rfl)]
  simp only [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_unique, e, leviBlockEquiv,
    Equiv.coe_fn_mk]

private def leviSliceWeight {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (row : Fin (M₀ + 1)) (u : Σ k : Fin (a + b + 1), Fin (leviBlockSizes n m k)) : ℤ :=
  Fin.lastCases
    (if h1 : u.1.1 < a then -c ⟨u.1.1, h1⟩
     else if h2 : u.1.1 < a + b then -d ⟨u.1.1 - a, by omega⟩
     else -(q : ℤ))
    (fun p ↦
      if h1 : u.1.1 < a then
        ∑ l : Fin s, if (finProdFinEquiv.symm ((eS₀ p).1.emb l)).1 =
          blockEquiv n hn ⟨⟨u.1.1, h1⟩, finCongr (by simp [leviBlockSizes, h1]) u.2⟩
          then 1 else 0
      else if h2 : u.1.1 < a + b then
        ∑ l : Fin s, if (finProdFinEquiv.symm ((eS₀ p).1.emb l)).2 =
          blockEquiv m hm ⟨⟨u.1.1 - a, by omega⟩,
            finCongr (by simp [leviBlockSizes, h1, h2]) u.2⟩
          then 1 else 0
      else 1) row

private lemma leviSliceWeight_last_idxA {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (i : Fin a) (x : Fin (n i)) :
    leviSliceWeight hn hm α β μ₀ q c d eS₀ (Fin.last M₀)
      ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩ = -c i := by
  simp [leviSliceWeight, leviIdxA, i.2]

private lemma leviSliceWeight_last_idxB {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (j : Fin b) (y : Fin (m j)) :
    leviSliceWeight hn hm α β μ₀ q c d eS₀ (Fin.last M₀)
      ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩ = -d j := by
  have h1 : ¬ (a + j.1 < a) := by omega
  have h2 : a + j.1 < a + b := by omega
  simp [leviSliceWeight, leviIdxB, h1, h2]

private lemma leviSliceWeight_last_idxT {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀}) :
    leviSliceWeight hn hm α β μ₀ q c d eS₀ (Fin.last M₀)
      ⟨leviIdxT a b, finCongr (leviBlockSizes_idxT n m).symm 0⟩ = -(q : ℤ) := by
  have h1 : ¬ (a + b < a) := by omega
  simp [leviSliceWeight, leviIdxT, h1]

private lemma leviSliceWeight_castSucc_idxA {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (p : Fin M₀) (i : Fin a) (x : Fin (n i)) :
    leviSliceWeight hn hm α β μ₀ q c d eS₀ p.castSucc
      ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩ =
    ∑ l : Fin s, if (finProdFinEquiv.symm ((eS₀ p).1.emb l)).1 =
      blockEquiv n hn ⟨i, x⟩ then 1 else 0 := by
  simp only [leviSliceWeight, Fin.lastCases_castSucc, leviIdxA, i.2, ↓reduceDIte]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2

private lemma leviSliceWeight_castSucc_idxB {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (p : Fin M₀) (j : Fin b) (y : Fin (m j)) :
    leviSliceWeight hn hm α β μ₀ q c d eS₀ p.castSucc
      ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩ =
    ∑ l : Fin s, if (finProdFinEquiv.symm ((eS₀ p).1.emb l)).2 =
      blockEquiv m hm ⟨j, y⟩ then 1 else 0 := by
  have h1 : ¬ (a + j.1 < a) := by omega
  have h2 : a + j.1 < a + b := by omega
  simp only [leviSliceWeight, Fin.lastCases_castSucc, leviIdxB, h1, h2, ↓reduceDIte]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2
  apply congrArg (blockEquiv m hm)
  have hj : (⟨a + j.1 - a, by omega⟩ : Fin b) = j := Fin.ext (Nat.add_sub_cancel_left a j.1)
  refine Sigma.ext hj ?_
  rw [Fin.heq_ext_iff (congrArg m hj)]; rfl

private lemma leviSliceWeight_castSucc_idxT {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (p : Fin M₀) :
    leviSliceWeight hn hm α β μ₀ q c d eS₀ p.castSucc
      ⟨leviIdxT a b, finCongr (leviBlockSizes_idxT n m).symm 0⟩ = 1 := by
  have h1 : ¬ (a + b < a) := by omega
  simp [leviSliceWeight, leviIdxT, h1]

private def leviPolyA {a b : ℕ} (n : Fin a → ℕ) (m : Fin b → ℕ) (i : Fin a) :
    Matrix (Fin (n i)) (Fin (n i)) (MvPolynomial (BlockGroupVar (leviBlockSizes n m)) ℤ) :=
  Matrix.of fun x y ↦ MvPolynomial.X (Sum.inl ⟨leviIdxA i,
    finCongr (leviBlockSizes_idxA n m i).symm x,
    finCongr (leviBlockSizes_idxA n m i).symm y⟩)

private def leviPolyB {a b : ℕ} (n : Fin a → ℕ) (m : Fin b → ℕ) (j : Fin b) :
    Matrix (Fin (m j)) (Fin (m j)) (MvPolynomial (BlockGroupVar (leviBlockSizes n m)) ℤ) :=
  Matrix.of fun x y ↦ MvPolynomial.X (Sum.inl ⟨leviIdxB j,
    finCongr (leviBlockSizes_idxB n m j).symm x,
    finCongr (leviBlockSizes_idxB n m j).symm y⟩)

private def leviPolyT {a b : ℕ} (n : Fin a → ℕ) (m : Fin b → ℕ) :
    MvPolynomial (BlockGroupVar (leviBlockSizes n m)) ℤ :=
  MvPolynomial.X (Sum.inl ⟨leviIdxT a b,
    finCongr (leviBlockSizes_idxT n m).symm 0,
    finCongr (leviBlockSizes_idxT n m).symm 0⟩)

private def leviPolyC {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂) :
    Matrix (PluckerIdx (r₁ * r₂) s) (PluckerIdx (r₁ * r₂) s)
      (MvPolynomial (BlockGroupVar (leviBlockSizes n m)) ℤ) :=
  compoundMatrix s (kronMatrix (blockDiagMat hn (leviPolyA n m)) (blockDiagMat hm (leviPolyB n m)))

private def leviPolyChar {a b : ℕ} (n : Fin a → ℕ) (m : Fin b → ℕ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ) :
    MvPolynomial (BlockGroupVar (leviBlockSizes n m)) ℤ :=
  (∏ i : Fin a, zpowPoly (leviPolyA n m i).det (MvPolynomial.X (Sum.inr (leviIdxA i))) (-c i)) *
  (∏ j : Fin b, zpowPoly (leviPolyB n m j).det (MvPolynomial.X (Sum.inr (leviIdxB j))) (-d j)) *
  zpowPoly (leviPolyT n m) (MvPolynomial.X (Sum.inr (leviIdxT a b))) (-(q : ℤ))

private def leviSlicePoly {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀}) :
    Matrix (Fin (M₀ + 1)) (Fin (M₀ + 1))
      (MvPolynomial (BlockGroupVar (leviBlockSizes n m)) ℤ) :=
  fun i j ↦ Fin.lastCases
    (Fin.lastCases (leviPolyChar n m q c d) (fun _ ↦ 0) j)
    (fun p ↦ Fin.lastCases 0
      (fun p' ↦ leviPolyT n m * leviPolyC hn hm (eS₀ p).1 (eS₀ p').1) j) i

private lemma eval_leviPolyA {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (g : ∀ k, GL (Fin (leviBlockSizes n m k)) R) (i : Fin a) :
    (leviPolyA n m i).map (MvPolynomial.aeval (blockGroupEval g)) = (leviUnpackA g i).val := by
  ext x y
  rw [Matrix.map_apply, leviUnpackA, glCongr_val]
  simp only [leviPolyA, Matrix.of_apply, MvPolynomial.aeval_X]
  rfl

private lemma eval_leviPolyB {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (g : ∀ k, GL (Fin (leviBlockSizes n m k)) R) (j : Fin b) :
    (leviPolyB n m j).map (MvPolynomial.aeval (blockGroupEval g)) = (leviUnpackB g j).val := by
  ext x y
  rw [Matrix.map_apply, leviUnpackB, glCongr_val]
  simp only [leviPolyB, Matrix.of_apply, MvPolynomial.aeval_X]
  rfl

private lemma eval_leviPolyT {R : Type*} [CommRing R] {a b : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (g : ∀ k, GL (Fin (leviBlockSizes n m k)) R) :
    MvPolynomial.aeval (blockGroupEval g) (leviPolyT n m) = (leviUnpackT g : R) := by
  rw [leviUnpackT_val]
  simp only [leviPolyT, MvPolynomial.aeval_X]
  rfl

private lemma eval_leviPolyC {R : Type*} [CommRing R] {a b r₁ r₂ s : ℕ}
    {n : Fin a → ℕ} {m : Fin b → ℕ} (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (g : ∀ k, GL (Fin (leviBlockSizes n m k)) R) (I J : PluckerIdx (r₁ * r₂) s) :
    MvPolynomial.aeval (blockGroupEval g) (leviPolyC hn hm I J) =
      compoundMatrix s (kronMatrix
        (blockDiagMat hn fun i ↦ (leviUnpackA g i).val)
        (blockDiagMat hm fun j ↦ (leviUnpackB g j).val)) I J := by
  have hmap := congrFun (congrFun (compoundMatrix_map s
    (MvPolynomial.aeval (blockGroupEval g)).toRingHom
    (kronMatrix (blockDiagMat hn (leviPolyA n m)) (blockDiagMat hm (leviPolyB n m)))) I) J
  rw [kronMatrix_map, blockDiagMat_map, blockDiagMat_map] at hmap
  simpa [leviPolyC, eval_leviPolyA, eval_leviPolyB] using hmap

private lemma eval_leviPolyChar {R : Type*} [CommRing R] {a b : ℕ}
    {n : Fin a → ℕ} {m : Fin b → ℕ} (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    (g : ∀ k, GL (Fin (leviBlockSizes n m k)) R) :
    MvPolynomial.aeval (blockGroupEval g) (leviPolyChar n m q c d) =
      (∏ i : Fin a, (((Matrix.GeneralLinearGroup.det (leviUnpackA g i)) ^ (-c i) : Rˣ) : R)) *
      (∏ j : Fin b, (((Matrix.GeneralLinearGroup.det (leviUnpackB g j)) ^ (-d j) : Rˣ) : R)) *
      (((leviUnpackT g ^ (-(q : ℤ)) : Rˣ) : R)) := by
  simp only [leviPolyChar, map_mul, map_prod, aeval_zpowPoly, eval_leviPolyT]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hdet : MvPolynomial.aeval (blockGroupEval g) (leviPolyA n m i).det =
          (Matrix.GeneralLinearGroup.det (leviUnpackA g i) : R) := by
        change (MvPolynomial.aeval (blockGroupEval g)).toRingHom (leviPolyA n m i).det = _
        rw [RingHom.map_det]
        change ((leviPolyA n m i).map (MvPolynomial.aeval (blockGroupEval g))).det = _
        rw [eval_leviPolyA g i]; rfl
      have hinv : MvPolynomial.aeval (blockGroupEval g)
          (MvPolynomial.X (R := ℤ) (Sum.inr (leviIdxA i))) =
          (((Matrix.GeneralLinearGroup.det (leviUnpackA g i))⁻¹ : Rˣ) : R) := by
        rw [MvPolynomial.aeval_X, leviUnpackA, glCongr_det]; rfl
      rw [hdet, hinv, zpowPoly_units]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hdet : MvPolynomial.aeval (blockGroupEval g) (leviPolyB n m j).det =
          (Matrix.GeneralLinearGroup.det (leviUnpackB g j) : R) := by
        change (MvPolynomial.aeval (blockGroupEval g)).toRingHom (leviPolyB n m j).det = _
        rw [RingHom.map_det]
        change ((leviPolyB n m j).map (MvPolynomial.aeval (blockGroupEval g))).det = _
        rw [eval_leviPolyB g j]; rfl
      have hinv : MvPolynomial.aeval (blockGroupEval g)
          (MvPolynomial.X (R := ℤ) (Sum.inr (leviIdxB j))) =
          (((Matrix.GeneralLinearGroup.det (leviUnpackB g j))⁻¹ : Rˣ) : R) := by
        rw [MvPolynomial.aeval_X, leviUnpackB, glCongr_det]; rfl
      rw [hdet, hinv, zpowPoly_units]
  · have hinvT : MvPolynomial.aeval (blockGroupEval g)
        (MvPolynomial.X (R := ℤ) (Sum.inr (leviIdxT a b))) = (((leviUnpackT g)⁻¹ : Rˣ) : R) := by
      rw [MvPolynomial.aeval_X, leviUnpackT, glCongr_det]; rfl
    rw [hinvT, zpowPoly_units]

private lemma leviSliceRep_eval_one {R : Type*} [CommRing R]
    {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀}) :
    (fun i j ↦ MvPolynomial.aeval (blockGroupEval (R := R) (fun _ ↦ 1))
      (leviSlicePoly hn hm α β μ₀ q c d eS₀ i j)) =
      (1 : Matrix (Fin (M₀ + 1)) (Fin (M₀ + 1)) R) := by
  ext i j
  refine Fin.lastCases ?_ (fun p ↦ ?_) i <;> refine Fin.lastCases ?_ (fun p' ↦ ?_) j
  · simp [leviSlicePoly, eval_leviPolyChar, leviUnpackA, leviUnpackB, leviUnpackT, glCongr_one]
  · simp [leviSlicePoly, (Fin.castSucc_ne_last p').symm]
  · simp [leviSlicePoly, Fin.castSucc_ne_last p]
  · simp only [leviSlicePoly, Fin.lastCases_castSucc, map_mul, eval_leviPolyT,
      eval_leviPolyC, Matrix.one_apply, Fin.castSucc_inj]
    have hT1 : (leviUnpackT (R := R) (n := n) (m := m) (fun _ ↦ 1) : R) = 1 := by
      simp [leviUnpackT, glCongr_one]
    have hA1 : (fun i ↦ (leviUnpackA (R := R) (n := n) (m := m) (fun _ ↦ 1) i).val) =
        fun _ ↦ (1 : Matrix _ _ R) := funext fun i ↦ by simp [leviUnpackA, glCongr_one]
    have hB1 : (fun j ↦ (leviUnpackB (R := R) (n := n) (m := m) (fun _ ↦ 1) j).val) =
        fun _ ↦ (1 : Matrix _ _ R) := funext fun j ↦ by simp [leviUnpackB, glCongr_one]
    rw [hT1, one_mul, hA1, hB1, blockDiagMat_one, blockDiagMat_one, kronMatrix_one,
      compoundMatrix_one, Matrix.one_apply]
    by_cases hp : p = p'
    · subst hp; simp
    · have hne : (eS₀ p).1 ≠ (eS₀ p').1 := fun heq ↦ hp (eS₀.injective (Subtype.ext heq))
      simp [hp, hne]

private lemma leviSliceRep_eval_mul {R : Type*} [CommRing R]
    {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (g h : ∀ k, GL (Fin (leviBlockSizes n m k)) R) :
    Matrix.of (fun i j ↦ MvPolynomial.aeval (blockGroupEval (fun k ↦ g k * h k))
      (leviSlicePoly hn hm α β μ₀ q c d eS₀ i j)) =
      Matrix.of (fun i j ↦ MvPolynomial.aeval (blockGroupEval g)
        (leviSlicePoly hn hm α β μ₀ q c d eS₀ i j)) *
      Matrix.of (fun i j ↦ MvPolynomial.aeval (blockGroupEval h)
        (leviSlicePoly hn hm α β μ₀ q c d eS₀ i j)) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun p ↦ ?_) i <;> refine Fin.lastCases ?_ (fun p' ↦ ?_) j
  · simp only [Matrix.of_apply, leviSlicePoly, Fin.lastCases_last, Fin.lastCases_castSucc,
      map_zero, zero_mul, Finset.sum_const_zero, zero_add, eval_leviPolyChar]
    have hmulA : ∀ i, leviUnpackA (fun k ↦ g k * h k) i = leviUnpackA g i * leviUnpackA h i :=
      fun i ↦ map_mul (glCongr _) _ _
    have hmulB : ∀ j, leviUnpackB (fun k ↦ g k * h k) j = leviUnpackB g j * leviUnpackB h j :=
      fun j ↦ map_mul (glCongr _) _ _
    have hmulT : leviUnpackT (fun k ↦ g k * h k) = leviUnpackT g * leviUnpackT h := by
      simp only [leviUnpackT, map_mul]
    simp only [hmulA, hmulB, hmulT, map_mul, mul_zpow, Units.val_mul, Finset.prod_mul_distrib]
    ring
  · simp [leviSlicePoly]
  · simp [leviSlicePoly]
  · simp only [Matrix.of_apply, leviSlicePoly, Fin.lastCases_castSucc, Fin.lastCases_last,
      map_zero, zero_mul, add_zero, map_mul, eval_leviPolyT, eval_leviPolyC]
    have hmulA : ∀ i, (leviUnpackA (fun k ↦ g k * h k) i).val =
        (leviUnpackA g i).val * (leviUnpackA h i).val :=
      fun i ↦ congrArg Units.val (map_mul (glCongr _) (g _) (h _))
    have hmulB : ∀ j, (leviUnpackB (fun k ↦ g k * h k) j).val =
        (leviUnpackB g j).val * (leviUnpackB h j).val :=
      fun j ↦ congrArg Units.val (map_mul (glCongr _) (g _) (h _))
    have hmulT : (leviUnpackT (fun k ↦ g k * h k) : R) =
        (leviUnpackT g : R) * (leviUnpackT h : R) := by
      have hu : leviUnpackT (fun k ↦ g k * h k) = leviUnpackT g * leviUnpackT h := by
        simp only [leviUnpackT, map_mul]
      rw [hu, Units.val_mul]
    rw [hmulT]
    simp only [hmulA, hmulB]
    rw [blockDiagMat_mul hn, blockDiagMat_mul hm, kronMatrix_mul, compoundMatrix_mul,
      Matrix.mul_apply]
    set Cg := compoundMatrix s (kronMatrix
      (blockDiagMat hn fun i ↦ (leviUnpackA g i).val)
      (blockDiagMat hm fun j ↦ (leviUnpackB g j).val))
    set Ch := compoundMatrix s (kronMatrix
      (blockDiagMat hn fun i ↦ (leviUnpackA h i).val)
      (blockDiagMat hm fun j ↦ (leviUnpackB h j).val))
    have hsum_slice : ∑ K : PluckerIdx (r₁ * r₂) s, Cg (eS₀ p).1 K * Ch K (eS₀ p').1 =
        ∑ q : Fin M₀, Cg (eS₀ p).1 (eS₀ q).1 * Ch (eS₀ q).1 (eS₀ p').1 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun q : Fin M₀ ↦ (eS₀ q).1))]
      · rw [Finset.sum_image (fun q₁ _ q₂ _ hq ↦ eS₀.injective (Subtype.ext hq))]
      · intro K _ hK
        have hne : pluckerWeight (blockWeight hn α) (blockWeight hm β) (eS₀ p).1 ≠
            pluckerWeight (blockWeight hn α) (blockWeight hm β) K := by
          intro heq
          rw [(eS₀ p).2] at heq
          exact hK (Finset.mem_image.mpr ⟨eS₀.symm ⟨K, heq.symm⟩, Finset.mem_univ _, by simp⟩)
        dsimp only [Cg]
        rw [compoundMatrix_blockDiag_eq_zero_of_ne_weight hn hm α β _ _ hne, zero_mul]
    rw [hsum_slice, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring

private lemma prod_fiberwise_blockEquiv {R : Type*} [CommRing R] {k r s : ℕ}
    {sz : Fin k → ℕ} (hsz : ∑ i, sz i = r) (g : Fin s → Fin r) (d : Fin r → Rˣ) :
    ∏ l : Fin s, (d (g l) : R) =
      ∏ i : Fin k, ∏ x : Fin (sz i),
        (d (blockEquiv sz hsz ⟨i, x⟩) : R) ^
          (∑ l : Fin s, if g l = blockEquiv sz hsz ⟨i, x⟩ then 1 else 0) := by
  have hfib : ∏ l : Fin s, (d (g l) : R) =
      ∏ u : Fin r, (d u : R) ^ (∑ l : Fin s, if g l = u then 1 else 0) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [Finset.prod_congr rfl (fun l hl ↦ by rw [(Finset.mem_filter.mp hl).2]),
      Finset.prod_const, Finset.card_filter]
  rw [hfib, ← Fintype.prod_equiv (blockEquiv sz hsz)
    (fun z ↦ (d (blockEquiv sz hsz z) : R) ^
      (∑ l : Fin s, if g l = blockEquiv sz hsz z then 1 else 0)) _ (fun _ ↦ rfl),
    Fintype.prod_sigma]

private lemma leviSliceRep_eval_diag_last {R : Type*} [CommRing R]
    {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (t : ∀ k, Fin (leviBlockSizes n m k) → Rˣ) :
    MvPolynomial.aeval (blockGroupEval (fun k ↦ glDiagonal (t k)))
      (leviPolyChar n m q c d) =
      ∏ u : Σ k, Fin (leviBlockSizes n m k),
        (((t u.1 u.2) ^ (leviSliceWeight hn hm α β μ₀ q c d eS₀ (Fin.last M₀) u) : Rˣ) : R) := by
  rw [eval_leviPolyChar, prod_leviBlock_fn]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hA : leviUnpackA (fun k ↦ glDiagonal (t k)) i =
          glDiagonal (fun x ↦ t (leviIdxA i) (finCongr (leviBlockSizes_idxA n m i).symm x)) :=
        glCongr_glDiagonal (leviBlockSizes_idxA n m i) (t (leviIdxA i))
      have hdet : Matrix.GeneralLinearGroup.det (leviUnpackA (fun k ↦ glDiagonal (t k)) i) =
          ∏ x : Fin (n i), t (leviIdxA i) (finCongr (leviBlockSizes_idxA n m i).symm x) := by
        apply Units.ext
        change (leviUnpackA (fun k ↦ glDiagonal (t k)) i).val.det =
          ((Units.coeHom R) (∏ x : Fin (n i),
            t (leviIdxA i) (finCongr (leviBlockSizes_idxA n m i).symm x)))
        rw [hA, glDiagonal_val, Matrix.det_diagonal, map_prod]; rfl
      rw [hdet, ← Finset.prod_zpow]
      change ((Units.coeHom R) (∏ x : Fin (n i), _)) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun x _ ↦ by rw [leviSliceWeight_last_idxA]; rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hB : leviUnpackB (fun k ↦ glDiagonal (t k)) j =
          glDiagonal (fun y ↦ t (leviIdxB j) (finCongr (leviBlockSizes_idxB n m j).symm y)) :=
        glCongr_glDiagonal (leviBlockSizes_idxB n m j) (t (leviIdxB j))
      have hdet : Matrix.GeneralLinearGroup.det (leviUnpackB (fun k ↦ glDiagonal (t k)) j) =
          ∏ y : Fin (m j), t (leviIdxB j) (finCongr (leviBlockSizes_idxB n m j).symm y) := by
        apply Units.ext
        change (leviUnpackB (fun k ↦ glDiagonal (t k)) j).val.det =
          ((Units.coeHom R) (∏ y : Fin (m j),
            t (leviIdxB j) (finCongr (leviBlockSizes_idxB n m j).symm y)))
        rw [hB, glDiagonal_val, Matrix.det_diagonal, map_prod]; rfl
      rw [hdet, ← Finset.prod_zpow]
      change ((Units.coeHom R) (∏ y : Fin (m j), _)) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun y _ ↦ by rw [leviSliceWeight_last_idxB]; rfl
  · have hT : leviUnpackT (fun k ↦ glDiagonal (t k)) =
        t (leviIdxT a b) (finCongr (leviBlockSizes_idxT n m).symm 0) := by
      apply Units.ext; rw [leviUnpackT_val]; simp
    rw [hT, leviSliceWeight_last_idxT]

private lemma leviSliceRep_eval_diag {R : Type*} [CommRing R]
    {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (t : ∀ k, Fin (leviBlockSizes n m k) → Rˣ) :
    (fun i j ↦ MvPolynomial.aeval (blockGroupEval (fun k ↦ glDiagonal (t k)))
      (leviSlicePoly hn hm α β μ₀ q c d eS₀ i j)) =
      Matrix.diagonal (fun i ↦ ∏ u : Σ k, Fin (leviBlockSizes n m k),
        (((t u.1 u.2) ^ (leviSliceWeight hn hm α β μ₀ q c d eS₀ i u) : Rˣ) : R)) := by
  ext i j
  refine Fin.lastCases ?_ (fun p ↦ ?_) i <;> refine Fin.lastCases ?_ (fun p' ↦ ?_) j
  · simp only [leviSlicePoly, Fin.lastCases_last, Matrix.diagonal_apply_eq]
    exact leviSliceRep_eval_diag_last hn hm α β μ₀ q c d eS₀ t
  · simp [leviSlicePoly, Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last p').symm]
  · simp [leviSlicePoly]
  · simp only [leviSlicePoly, Fin.lastCases_castSucc, map_mul, eval_leviPolyT, eval_leviPolyC]
    have hA : (fun i ↦ (leviUnpackA (fun k ↦ glDiagonal (t k)) i).val) =
        fun i ↦ Matrix.diagonal (fun x ↦
          (t (leviIdxA i) (finCongr (leviBlockSizes_idxA n m i).symm x) : R)) := by
      funext i; rw [leviUnpackA, glCongr_glDiagonal, glDiagonal_val]
    have hB : (fun j ↦ (leviUnpackB (fun k ↦ glDiagonal (t k)) j).val) =
        fun j ↦ Matrix.diagonal (fun y ↦
          (t (leviIdxB j) (finCongr (leviBlockSizes_idxB n m j).symm y) : R)) := by
      funext j; rw [leviUnpackB, glCongr_glDiagonal, glDiagonal_val]
    have hT : (leviUnpackT (fun k ↦ glDiagonal (t k)) : R) =
        (t (leviIdxT a b) (finCongr (leviBlockSizes_idxT n m).symm 0) : R) := by
      rw [leviUnpackT_val]; simp
    rw [hA, hB, hT, blockDiagMat_diagonal hn, blockDiagMat_diagonal hm, kronMatrix_diagonal,
      compoundMatrix_diagonal]
    by_cases hp : p = p'
    · subst hp
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, prod_leviBlock_fn,
        leviSliceWeight_castSucc_idxT, zpow_one, mul_comm _ (t (leviIdxT a b) _ : R)]
      congr 1
      let d₁ : Fin r₁ → Rˣ := fun u ↦
        t (leviIdxA ((blockEquiv n hn).symm u).1)
          (finCongr (leviBlockSizes_idxA n m _).symm ((blockEquiv n hn).symm u).2)
      let d₂ : Fin r₂ → Rˣ := fun v ↦
        t (leviIdxB ((blockEquiv m hm).symm v).1)
          (finCongr (leviBlockSizes_idxB n m _).symm ((blockEquiv m hm).symm v).2)
      have hprod_emb : ∀ (f : Fin (r₁ * r₂) → R),
          ∏ x ∈ (eS₀ p).1.1, f x = ∏ l : Fin s, f ((eS₀ p).1.emb l) := fun f ↦ by
        have himg : Finset.univ.image (eS₀ p).1.emb = (eS₀ p).1.1 := by
          ext x; simp [← Set.mem_range, PluckerIdx.range_emb]
        rw [← himg, Finset.prod_image fun _ _ _ _ h ↦ (eS₀ p).1.emb.injective h]
      rw [hprod_emb, Finset.prod_mul_distrib]
      congr 1
      · change (∏ l : Fin s, (d₁ (finProdFinEquiv.symm ((eS₀ p).1.emb l)).1 : R)) = _
        rw [prod_fiberwise_blockEquiv hn (fun l ↦ (finProdFinEquiv.symm ((eS₀ p).1.emb l)).1) d₁]
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
        have hwtA : leviSliceWeight hn hm α β μ₀ q c d eS₀ p.castSucc
            ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩ =
            ((∑ l : Fin s, if (finProdFinEquiv.symm ((eS₀ p).1.emb l)).1 =
              blockEquiv n hn ⟨i, x⟩ then 1 else 0 : ℕ) : ℤ) := by
          rw [leviSliceWeight_castSucc_idxA]; simp
        rw [hwtA, zpow_natCast, Units.val_pow_eq_pow_val]
        dsimp only [d₁]
        generalize hw : (blockEquiv n hn).symm (blockEquiv n hn ⟨i, x⟩) = w
        rw [Equiv.symm_apply_apply] at hw; subst hw; rfl
      · change (∏ l : Fin s, (d₂ (finProdFinEquiv.symm ((eS₀ p).1.emb l)).2 : R)) = _
        rw [prod_fiberwise_blockEquiv hm (fun l ↦ (finProdFinEquiv.symm ((eS₀ p).1.emb l)).2) d₂]
        refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
        have hwtB : leviSliceWeight hn hm α β μ₀ q c d eS₀ p.castSucc
            ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩ =
            ((∑ l : Fin s, if (finProdFinEquiv.symm ((eS₀ p).1.emb l)).2 =
              blockEquiv m hm ⟨j, y⟩ then 1 else 0 : ℕ) : ℤ) := by
          rw [leviSliceWeight_castSucc_idxB]; simp
        rw [hwtB, zpow_natCast, Units.val_pow_eq_pow_val]
        dsimp only [d₂]
        generalize hw : (blockEquiv m hm).symm (blockEquiv m hm ⟨j, y⟩) = w
        rw [Equiv.symm_apply_apply] at hw; subst hw; rfl
    · have hne : (eS₀ p).1 ≠ (eS₀ p').1 := fun heq ↦ hp (eS₀.injective (Subtype.ext heq))
      rw [Matrix.diagonal_apply_ne _ hne, mul_zero,
        Matrix.diagonal_apply_ne _ (Fin.castSucc_injective _ |>.ne hp)]

private def leviSliceRep {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀}) :
    BlockLinearRep.{u} (leviBlockSizes n m) (M₀ + 1) :=
  { poly := leviSlicePoly hn hm α β μ₀ q c d eS₀
    eval_one := fun _ _ ↦ leviSliceRep_eval_one hn hm α β μ₀ q c d eS₀
    eval_mul := fun _ _ g h ↦ leviSliceRep_eval_mul hn hm α β μ₀ q c d eS₀ g h
    weight := leviSliceWeight hn hm α β μ₀ q c d eS₀
    eval_diag := fun _ _ t ↦ leviSliceRep_eval_diag hn hm α β μ₀ q c d eS₀ t }

private lemma leviSliceRep_weight {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀}) :
    (leviSliceRep.{u} hn hm α β μ₀ q c d eS₀).weight =
      leviSliceWeight hn hm α β μ₀ q c d eS₀ := rfl

private lemma poly_eq_of_forall_eval_eq {K : Type*} [Field K] [CharZero K]
    (p q : Polynomial K) (h : ∀ z : K, p.eval z = q.eval z) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q (by simpa [h] using Set.infinite_univ)

private def coeffLastPoly {M₀ : ℕ} (P : MvPolynomial (Fin (M₀ + 1)) ℤ) (e : ℕ) :
    MvPolynomial (Fin M₀) ℤ :=
  ∑ s ∈ P.support.filter (fun s ↦ s (Fin.last M₀) = e),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun p : Fin M₀ ↦ s p.castSucc))
      (P.coeff s)

private lemma aeval_snoc_eq_sum_coeffLastPoly {K : Type*} [Field K] {M₀ : ℕ}
    (P : MvPolynomial (Fin (M₀ + 1)) ℤ) (u : Fin M₀ → K) (z : K) :
    MvPolynomial.aeval (Fin.snoc u z) P =
      ∑ e ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval u (coeffLastPoly P e) * z ^ e := by
  classical
  have hdeg : ∀ s ∈ P.support, s (Fin.last M₀) ∈ Finset.range (P.totalDegree + 1) := by
    intro s hs
    rw [Finset.mem_range]
    have hle : s (Fin.last M₀) ≤ s.sum (fun _ k ↦ k) := by
      by_cases h0 : s (Fin.last M₀) = 0
      · omega
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
    have htd : s.sum (fun _ k ↦ k) ≤ P.totalDegree :=
      Finset.le_sup (f := fun s : Fin (M₀ + 1) →₀ ℕ ↦ s.sum fun _ k ↦ k) hs
    omega
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Fin (M₀ + 1) →₀ ℕ ↦ s (Fin.last M₀)) hdeg]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [coeffLastPoly, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hse : s (Fin.last M₀) = e := (Finset.mem_filter.mp hs).2
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one,
    mul_assoc]
  congr 1
  have hR : (Finsupp.equivFunOnFinite.symm (fun p : Fin M₀ ↦ s p.castSucc)).prod
      (fun p k ↦ u p ^ k) = ∏ p : Fin M₀, u p ^ s p.castSucc := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun p _ ↦ by simp
  rw [hR, Fin.prod_univ_castSucc, Fin.snoc_last, hse]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ by simp

private lemma leviSliceRep_eval_mulVec {L : Type u} [CommRing L]
    {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (g : ∀ k, GL (Fin (leviBlockSizes n m k)) L) (u : Fin M₀ → L) (z : L) :
    (leviSliceRep.{u} hn hm α β μ₀ q c d eS₀).eval g *ᵥ Fin.snoc u z = Fin.snoc
      (fun p : Fin M₀ ↦ (leviUnpackT g : L) * ∑ p' : Fin M₀,
        compoundMatrix s (kronMatrix
          (blockDiagMat hn fun i ↦ (leviUnpackA g i).val)
          (blockDiagMat hm fun j ↦ (leviUnpackB g j).val)) (eS₀ p).1 (eS₀ p').1 * u p')
      ((∏ i : Fin a, (((Matrix.GeneralLinearGroup.det (leviUnpackA g i)) ^ (-c i) : Lˣ) : L)) *
       (∏ j : Fin b, (((Matrix.GeneralLinearGroup.det (leviUnpackB g j)) ^ (-d j) : Lˣ) : L)) *
       (((leviUnpackT g ^ (-(q : ℤ)) : Lˣ) : L)) * z) := by
  have hρ_eval : ∀ i j : Fin (M₀ + 1),
      (leviSliceRep.{u} hn hm α β μ₀ q c d eS₀).eval g i j =
        MvPolynomial.aeval (blockGroupEval g) (leviSlicePoly hn hm α β μ₀ q c d eS₀ i j) :=
    fun _ _ ↦ rfl
  ext row
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun p ↦ ?_) row
  · simp only [Fin.snoc_last, hρ_eval, leviSlicePoly, Fin.lastCases_last, Fin.lastCases_castSucc,
      map_zero, zero_mul, Finset.sum_const_zero, zero_add, eval_leviPolyChar]
  · simp only [Fin.snoc_castSucc, hρ_eval, leviSlicePoly, Fin.lastCases_castSucc,
      Fin.lastCases_last, map_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [map_mul, eval_leviPolyT, eval_leviPolyC, mul_assoc]

private lemma sum_plucker_block_indicator {k r s : ℕ} {sz : Fin k → ℕ}
    (hsz : ∑ i, sz i = r) (g : Fin s → Fin r) (μ : ∀ i : Fin k, Fin (sz i) → ℤ) :
    (∑ i : Fin k, ∑ x : Fin (sz i),
      (∑ l : Fin s, if g l = blockEquiv sz hsz ⟨i, x⟩ then (1 : ℤ) else 0) * μ i x) =
      ∑ l : Fin s, μ ((blockEquiv sz hsz).symm (g l)).1 ((blockEquiv sz hsz).symm (g l)).2 := by
  have hstep : ∀ i : Fin k, ∀ x : Fin (sz i),
      (∑ l : Fin s, if g l = blockEquiv sz hsz ⟨i, x⟩ then (1 : ℤ) else 0) * μ i x =
      ∑ l : Fin s, if g l = blockEquiv sz hsz ⟨i, x⟩ then μ i x else 0 := fun i x ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
  simp_rw [hstep]
  rw [← Fintype.sum_sigma (f := fun z : Σ i : Fin k, Fin (sz i) ↦
      ∑ l : Fin s, if g l = blockEquiv sz hsz z then μ z.1 z.2 else 0),
    Fintype.sum_equiv (blockEquiv sz hsz)
      (fun z ↦ ∑ l : Fin s, if g l = blockEquiv sz hsz z then μ z.1 z.2 else 0)
      (fun u ↦ ∑ l : Fin s, if g l = u then
        μ ((blockEquiv sz hsz).symm u).1 ((blockEquiv sz hsz).symm u).2 else 0)
      (fun z ↦ by
        generalize hw : (blockEquiv sz hsz).symm (blockEquiv sz hsz z) = w
        rw [Equiv.symm_apply_apply] at hw; subst hw; rfl),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma leviSlice_weight_castSucc_sum {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (μ : (Σ k, Fin (leviBlockSizes n m k)) → ℤ) (p : Fin M₀) :
    ∑ u, (leviSliceRep.{u} hn hm α β μ₀ q c d eS₀).weight p.castSucc u * μ u =
      pluckerWeight
        (fun x ↦ μ ⟨leviIdxA ((blockEquiv n hn).symm x).1,
          finCongr (leviBlockSizes_idxA n m _).symm ((blockEquiv n hn).symm x).2⟩)
        (fun y ↦ μ ⟨leviIdxB ((blockEquiv m hm).symm y).1,
          finCongr (leviBlockSizes_idxB n m _).symm ((blockEquiv m hm).symm y).2⟩) (eS₀ p).1 +
      μ ⟨leviIdxT a b, finCongr (leviBlockSizes_idxT n m).symm 0⟩ := by
  rw [leviSliceRep_weight, sum_leviBlock_fn, leviSliceWeight_castSucc_idxT, one_mul]
  congr 1
  have hA := sum_plucker_block_indicator hn
    (fun l : Fin s ↦ (finProdFinEquiv.symm ((eS₀ p).1.emb l)).1)
    (fun i x ↦ μ ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩)
  have hB := sum_plucker_block_indicator hm
    (fun l : Fin s ↦ (finProdFinEquiv.symm ((eS₀ p).1.emb l)).2)
    (fun j y ↦ μ ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩)
  simp only [leviSliceWeight_castSucc_idxA, leviSliceWeight_castSucc_idxB]
  rw [hA, hB, ← Finset.sum_add_distrib]
  rfl

private lemma leviSlice_weight_last_sum {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (μ : (Σ k, Fin (leviBlockSizes n m k)) → ℤ) :
    ∑ u, (leviSliceRep.{u} hn hm α β μ₀ q c d eS₀).weight (Fin.last M₀) u * μ u =
      -((∑ i : Fin a, c i * ∑ x : Fin (n i),
          μ ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩) +
        (∑ j : Fin b, d j * ∑ y : Fin (m j),
          μ ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩) +
        (q : ℤ) * μ ⟨leviIdxT a b, finCongr (leviBlockSizes_idxT n m).symm 0⟩) := by
  rw [leviSliceRep_weight, sum_leviBlock_fn]
  have hA : ∑ i : Fin a, ∑ x : Fin (n i),
      leviSliceWeight hn hm α β μ₀ q c d eS₀ (Fin.last M₀)
        ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩ *
        μ ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩ =
      -(∑ i : Fin a, c i * ∑ x : Fin (n i),
        μ ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [leviSliceWeight_last_idxA, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
  have hB : ∑ j : Fin b, ∑ y : Fin (m j),
      leviSliceWeight hn hm α β μ₀ q c d eS₀ (Fin.last M₀)
        ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩ *
        μ ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩ =
      -(∑ j : Fin b, d j * ∑ y : Fin (m j),
        μ ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [leviSliceWeight_last_idxB, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [hA, hB, leviSliceWeight_last_idxT, neg_mul]
  ring

private lemma leviSlice_semistable {K : Type u} [Field K]
    {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (hq : 0 < q) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (ω₀ : PluckerIdx (r₁ * r₂) s → K)
    (hω₀_supp : ∀ I, pluckerWeight (blockWeight hn α) (blockWeight hm β) I ≠ μ₀ → ω₀ I = 0)
    (hlevi : ∀ (h₁ : ∀ i : Fin a, GL (Fin (n i)) (AlgebraicClosure K))
       (h₂ : ∀ j : Fin b, GL (Fin (m j)) (AlgebraicClosure K))
       (μ₁ : ∀ i : Fin a, Fin (n i) → ℤ)
       (μ₂ : ∀ j : Fin b, Fin (m j) → ℤ),
       ∃ I : PluckerIdx (r₁ * r₂) s,
         (compoundMatrix s (kronMatrix
           (blockDiagMat hn (fun i ↦ (h₁ i : Matrix _ _ (AlgebraicClosure K))))
           (blockDiagMat hm (fun j ↦ (h₂ j : Matrix _ _ (AlgebraicClosure K))))) *ᵥ
           (algebraMap K (AlgebraicClosure K) ∘ ω₀)) I ≠ 0 ∧
         (q : ℤ) * pluckerWeight
           (fun p ↦ μ₁ ((blockEquiv n hn).symm p).1 ((blockEquiv n hn).symm p).2)
           (fun p ↦ μ₂ ((blockEquiv m hm).symm p).1 ((blockEquiv m hm).symm p).2) I ≤
           (∑ i : Fin a, c i * ∑ x : Fin (n i), μ₁ i x) +
           (∑ j : Fin b, d j * ∑ y : Fin (m j), μ₂ j y))
    (h : ∀ k, GL (Fin (leviBlockSizes n m k)) (AlgebraicClosure K))
    (μ : (Σ k, Fin (leviBlockSizes n m k)) → ℤ) :
    ∃ i : Fin (M₀ + 1),
      ((leviSliceRep.{u} hn hm α β μ₀ q c d eS₀).eval h *ᵥ
        (algebraMap K (AlgebraicClosure K) ∘ Fin.snoc (fun p : Fin M₀ ↦ ω₀ (eS₀ p).1) 1)) i ≠ 0 ∧
      ∑ u : Σ k, Fin (leviBlockSizes n m k),
        (leviSliceRep.{u} hn hm α β μ₀ q c d eS₀).weight i u * μ u ≤ 0 := by
  let F := AlgebraicClosure K
  let u₀ : Fin M₀ → K := fun p ↦ ω₀ (eS₀ p).1
  let h₁ : ∀ i, GL (Fin (n i)) F := leviUnpackA h
  let h₂ : ∀ j, GL (Fin (m j)) F := leviUnpackB h
  let μ₁ : ∀ i, Fin (n i) → ℤ :=
    fun i x ↦ μ ⟨leviIdxA i, finCongr (leviBlockSizes_idxA n m i).symm x⟩
  let μ₂ : ∀ j, Fin (m j) → ℤ :=
    fun j y ↦ μ ⟨leviIdxB j, finCongr (leviBlockSizes_idxB n m j).symm y⟩
  let τ : ℤ := μ ⟨leviIdxT a b, finCongr (leviBlockSizes_idxT n m).symm 0⟩
  have hvF : algebraMap K F ∘ Fin.snoc u₀ 1 = Fin.snoc (algebraMap K F ∘ u₀) 1 := by
    ext row; refine Fin.lastCases ?_ (fun _ ↦ ?_) row <;> simp
  rw [hvF, leviSliceRep_eval_mulVec hn hm α β μ₀ q c d eS₀ h (algebraMap K F ∘ u₀) 1]
  obtain ⟨I, hI_ne, hI_le⟩ := hlevi h₁ h₂ μ₁ μ₂
  have hI_mem : pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀ := by
    by_contra hne
    apply hI_ne
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    by_cases hJ : pluckerWeight (blockWeight hn α) (blockWeight hm β) J = μ₀
    · rw [compoundMatrix_blockDiag_eq_zero_of_ne_weight hn hm α β _ _ (by rw [hJ]; exact hne),
        zero_mul]
    · simp [hω₀_supp J hJ]
  let p : Fin M₀ := eS₀.symm ⟨I, hI_mem⟩
  have hp_eq : (eS₀ p).1 = I := by simp [p]
  have hwt_p := leviSlice_weight_castSucc_sum.{u} hn hm α β μ₀ q c d eS₀ μ p
  rw [hp_eq] at hwt_p
  have hwt_last := leviSlice_weight_last_sum.{u} hn hm α β μ₀ q c d eS₀ μ
  by_cases hle0 : pluckerWeight
      (fun x ↦ μ₁ ((blockEquiv n hn).symm x).1 ((blockEquiv n hn).symm x).2)
      (fun y ↦ μ₂ ((blockEquiv m hm).symm y).1 ((blockEquiv m hm).symm y).2) I + τ ≤ 0
  · refine ⟨p.castSucc, ?_, by rw [hwt_p]; exact hle0⟩
    rw [Fin.snoc_castSucc]
    refine mul_ne_zero (Units.ne_zero (leviUnpackT h)) ?_
    have hsum_eq : ∑ p' : Fin M₀,
        compoundMatrix s (kronMatrix
          (blockDiagMat hn fun i ↦ (h₁ i).val)
          (blockDiagMat hm fun j ↦ (h₂ j).val)) (eS₀ p).1 (eS₀ p').1 *
          (algebraMap K F ∘ u₀) p' =
        (compoundMatrix s (kronMatrix
          (blockDiagMat hn fun i ↦ (h₁ i).val)
          (blockDiagMat hm fun j ↦ (h₂ j).val)) *ᵥ
          (algebraMap K F ∘ ω₀)) I := by
      rw [hp_eq, Matrix.mulVec, dotProduct]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun q : Fin M₀ ↦ (eS₀ q).1))]
      · rw [Finset.sum_image (fun q₁ _ q₂ _ hq ↦ eS₀.injective (Subtype.ext hq))]; rfl
      · intro J _ hJ
        have hne : pluckerWeight (blockWeight hn α) (blockWeight hm β) J ≠ μ₀ := fun heq ↦
          hJ (Finset.mem_image.mpr ⟨eS₀.symm ⟨J, heq⟩, Finset.mem_univ _, by simp⟩)
        simp [hω₀_supp J hne]
    rw [hsum_eq]; exact hI_ne
  · push Not at hle0
    refine ⟨Fin.last M₀, ?_, ?_⟩
    · rw [Fin.snoc_last, mul_one]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (Units.ne_zero _)
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _
    · rw [hwt_last]
      have hmul_pos : 0 < (q : ℤ) * (pluckerWeight
          (fun x ↦ μ₁ ((blockEquiv n hn).symm x).1 ((blockEquiv n hn).symm x).2)
          (fun y ↦ μ₂ ((blockEquiv m hm).symm y).1 ((blockEquiv m hm).symm y).2) I + τ) :=
        mul_pos (Int.natCast_pos.mpr hq) hle0
      linarith

private lemma coeffLastPoly_eq_zero_of_not_mem_range {M₀ : ℕ}
    (P : MvPolynomial (Fin (M₀ + 1)) ℤ) {r : ℕ}
    (hr : r ∉ Finset.range (P.totalDegree + 1)) :
    coeffLastPoly P r = 0 := by
  simp only [coeffLastPoly]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  exfalso
  have hs_supp := (Finset.mem_filter.mp hs).1
  have hse := (Finset.mem_filter.mp hs).2
  have hle : s (Fin.last M₀) ≤ P.totalDegree := by
    by_cases h0 : s (Fin.last M₀) = 0
    · omega
    · exact le_trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0))
        (Finset.le_sup (f := fun s : Fin (M₀ + 1) →₀ ℕ ↦ s.sum fun _ k ↦ k) hs_supp)
  exact hr (Finset.mem_range.mpr (by omega))

private lemma coeffLastPoly_semiinvariant {K : Type u} [Field K] [CharZero K]
    {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (P : MvPolynomial (Fin (M₀ + 1)) ℤ)
    (hPinv : ∀ (g : ∀ k, GL (Fin (leviBlockSizes n m k)) K) (v : Fin (M₀ + 1) → K),
      MvPolynomial.aeval ((leviSliceRep.{u} hn hm α β μ₀ q c d eS₀).eval g *ᵥ v) P =
        MvPolynomial.aeval v P)
    (e : ℕ) (t : Kˣ) (h₁ : ∀ i, GL (Fin (n i)) K) (h₂ : ∀ j, GL (Fin (m j)) K)
    (u : Fin M₀ → K) :
    MvPolynomial.aeval
      (fun p : Fin M₀ ↦ (t : K) * ∑ p' : Fin M₀,
        compoundMatrix s (kronMatrix
          (blockDiagMat hn fun i ↦ (h₁ i).val)
          (blockDiagMat hm fun j ↦ (h₂ j).val)) (eS₀ p).1 (eS₀ p').1 * u p')
      (coeffLastPoly P e) =
      (t : K) ^ (e * q) *
        (∏ i : Fin a, (h₁ i).val.det ^ ((e : ℤ) * c i)) *
        (∏ j : Fin b, (h₂ j).val.det ^ ((e : ℤ) * d j)) *
        MvPolynomial.aeval u (coeffLastPoly P e) := by
  let g := leviPack h₁ h₂ t
  let u' : Fin M₀ → K := fun p ↦ (t : K) * ∑ p' : Fin M₀,
    compoundMatrix s (kronMatrix
      (blockDiagMat hn fun i ↦ (h₁ i).val)
      (blockDiagMat hm fun j ↦ (h₂ j).val)) (eS₀ p).1 (eS₀ p').1 * u p'
  let χ : Kˣ :=
    (∏ i : Fin a, (Matrix.GeneralLinearGroup.det (h₁ i)) ^ (-c i)) *
    (∏ j : Fin b, (Matrix.GeneralLinearGroup.det (h₂ j)) ^ (-d j)) *
    (t ^ (-(q : ℤ)))
  have hact : ∀ z : K,
      (leviSliceRep.{u} hn hm α β μ₀ q c d eS₀).eval g *ᵥ Fin.snoc u z =
        Fin.snoc u' ((χ : K) * z) := fun z ↦ by
    rw [leviSliceRep_eval_mulVec hn hm α β μ₀ q c d eS₀ g u z]
    congr 1
    · funext p; simp [u', g, leviUnpackA_pack, leviUnpackB_pack, leviUnpackT_pack]
    · simp only [χ, g, leviUnpackA_pack, leviUnpackB_pack, leviUnpackT_pack, Units.val_mul]
      congr 1; congr 1; congr 1
      · change _ = (Units.coeHom K) (∏ i : Fin a, _); rw [map_prod]; rfl
      · change _ = (Units.coeHom K) (∏ j : Fin b, _); rw [map_prod]; rfl
  let pL : Polynomial K := ∑ r ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (MvPolynomial.aeval u' (coeffLastPoly P r) * (χ : K) ^ r) * Polynomial.X ^ r
  let pR : Polynomial K := ∑ r ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (MvPolynomial.aeval u (coeffLastPoly P r)) * Polynomial.X ^ r
  have hp_eq : pL = pR := poly_eq_of_forall_eval_eq pL pR fun z ↦ by
    have h1 := hPinv g (Fin.snoc u z)
    rw [hact z, aeval_snoc_eq_sum_coeffLastPoly, aeval_snoc_eq_sum_coeffLastPoly] at h1
    change (Polynomial.evalRingHom z) pL = (Polynomial.evalRingHom z) pR
    simp only [pL, pR, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, mul_assoc]
  have he_eq : MvPolynomial.aeval u' (coeffLastPoly P e) * (χ : K) ^ e =
      MvPolynomial.aeval u (coeffLastPoly P e) := by
    by_cases he : e ∈ Finset.range (P.totalDegree + 1)
    · have h1 := congrArg (Polynomial.lcoeff K e) hp_eq
      simp only [pL, pR, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, he,
        ↓reduceIte] at h1
      exact h1
    · simp [coeffLastPoly_eq_zero_of_not_mem_range P he]
  have hχ_inv : ((χ⁻¹ : Kˣ) : K) ^ e =
      (t : K) ^ (e * q) *
        (∏ i : Fin a, (h₁ i).val.det ^ ((e : ℤ) * c i)) *
        (∏ j : Fin b, (h₂ j).val.det ^ ((e : ℤ) * d j)) := by
    have h1 : (χ⁻¹ : Kˣ) =
        (t ^ (q : ℤ)) *
        (∏ i : Fin a, (Matrix.GeneralLinearGroup.det (h₁ i)) ^ c i) *
        (∏ j : Fin b, (Matrix.GeneralLinearGroup.det (h₂ j)) ^ d j) := by
      simp only [χ, mul_inv, Finset.prod_inv_distrib, zpow_neg, inv_inv]; ac_rfl
    rw [h1, ← Units.val_pow_eq_pow_val, mul_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    simp only [Units.val_mul]
    congr 1
    · congr 1
      · rw [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul,
          mul_comm (q : ℤ), ← Nat.cast_mul, zpow_natCast]
      · change (Units.coeHom K) (∏ i : Fin a, _) = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val,
          ← zpow_natCast, ← zpow_mul, mul_comm (c i)]; rfl
    · change (Units.coeHom K) (∏ j : Fin b, _) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val,
        ← zpow_natCast, ← zpow_mul, mul_comm (d j)]; rfl
  calc MvPolynomial.aeval u' (coeffLastPoly P e)
      = (MvPolynomial.aeval u' (coeffLastPoly P e) * (χ : K) ^ e) * ((χ⁻¹ : Kˣ) : K) ^ e := by
          rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    _ = ((χ⁻¹ : Kˣ) : K) ^ e * MvPolynomial.aeval u (coeffLastPoly P e) := by
          rw [he_eq, mul_comm]
    _ = _ := by rw [hχ_inv]

private lemma coeffLastPoly_zero_vanish {K : Type*} [Field K] [CharZero K] {M₀ : ℕ}
    (P : MvPolynomial (Fin (M₀ + 1)) ℤ) (u₀ : Fin M₀ → K)
    (hP0 : MvPolynomial.eval 0 P = 0)
    (hscale : ∀ t : Kˣ,
      MvPolynomial.aeval (fun p ↦ (t : K) * u₀ p) (coeffLastPoly P 0) =
        MvPolynomial.aeval u₀ (coeffLastPoly P 0)) :
    MvPolynomial.aeval u₀ (coeffLastPoly P 0) = 0 := by
  let Q := coeffLastPoly P 0
  let poly_t : Polynomial K :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom K))
      (fun p : Fin M₀ ↦ Polynomial.C (u₀ p) * Polynomial.X) Q
  have heval_t : ∀ t : K, poly_t.eval t = MvPolynomial.aeval (fun p ↦ t * u₀ p) Q := fun t ↦ by
    have hr : (Polynomial.evalRingHom t).comp
        (MvPolynomial.eval₂Hom (Polynomial.C.comp (Int.castRingHom K))
          (fun p : Fin M₀ ↦ Polynomial.C (u₀ p) * Polynomial.X)) =
        (MvPolynomial.aeval (fun p ↦ t * u₀ p)).toRingHom :=
      MvPolynomial.ringHom_ext (fun z : ℤ ↦ by simp) fun p ↦ by
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Polynomial.coe_evalRingHom,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        exact mul_comm _ _
    exact RingHom.congr_fun hr Q
  have hpoly_eq : poly_t = Polynomial.C (MvPolynomial.aeval u₀ Q) := by
    have hmul : Polynomial.X * (poly_t - Polynomial.C (MvPolynomial.aeval u₀ Q)) = 0 :=
      poly_eq_of_forall_eval_eq _ _ fun t ↦ by
        by_cases ht : t = 0
        · simp [ht]
        · have hsc : MvPolynomial.aeval (fun p ↦ t * u₀ p) Q = MvPolynomial.aeval u₀ Q :=
            hscale (Units.mk0 t ht)
          rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
            heval_t t, hsc, sub_self, mul_zero, Polynomial.eval_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left Polynomial.X_ne_zero)
  have h0t := congrArg (Polynomial.eval 0) hpoly_eq
  rw [heval_t 0, Polynomial.eval_C] at h0t
  have h0_eq : MvPolynomial.aeval (fun _ : Fin M₀ ↦ (0 : K)) Q = 0 := by
    have h1 := aeval_snoc_eq_sum_coeffLastPoly P (0 : Fin M₀ → K) (0 : K)
    have hsnoc0 : Fin.snoc (α := fun _ ↦ K) (0 : Fin M₀ → K) (0 : K) = 0 := by
      ext row; refine Fin.lastCases ?_ (fun _ ↦ ?_) row <;> simp
    rw [hsnoc0] at h1
    have hP0K : MvPolynomial.aeval (0 : Fin (M₀ + 1) → K) P = 0 := by
      have hr : (MvPolynomial.aeval (0 : Fin (M₀ + 1) → K)).toRingHom =
          (Int.castRingHom K).comp (MvPolynomial.eval 0) :=
        MvPolynomial.ringHom_ext (fun z : ℤ ↦ by simp) (fun _ ↦ by simp)
      change (MvPolynomial.aeval (0 : Fin (M₀ + 1) → K)).toRingHom P = 0
      rw [hr, RingHom.comp_apply, hP0, map_zero]
    rw [hP0K] at h1
    rw [Finset.sum_eq_single 0] at h1
    · simpa [Q] using h1.symm
    · intro e _ he0; simp [zero_pow he0]
    · intro h0m; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0m
  have hfun0 : (fun p : Fin M₀ ↦ (0 : K) * u₀ p) = (fun _ : Fin M₀ ↦ (0 : K)) :=
    funext fun _ ↦ zero_mul _
  rw [hfun0, h0_eq] at h0t
  exact h0t.symm

/-- **Integral Levi semi-invariant polynomial**: given a Kempf block decomposition over a
characteristic-zero field `K` and a Levi-semistable minimal-weight Plücker slice `ω₀`, there exists
an integer-coefficient polynomial `f ∈ ℤ[X₁, ..., X_{M₀}]` and a positive integer `e > 0` such that
`f` is nonzero at `ω₀` and transforms with weight `(e * q, e * c, e * d)` under
`GL_1 × (∏ GL_{n_i}) × (∏ GL_{m_j})`. -/
theorem exists_levi_semiinvariant_poly {K : Type u} [Field K] [CharZero K]
    {a b r₁ r₂ s : ℕ} {n : Fin a → ℕ} {m : Fin b → ℕ}
    (hn : ∑ i, n i = r₁) (hm : ∑ j, m j = r₂)
    (α : Fin a → ℤ) (β : Fin b → ℤ) (μ₀ : ℤ)
    (q : ℕ) (hq : 0 < q) (c : Fin a → ℤ) (d : Fin b → ℤ)
    {M₀ : ℕ} (eS₀ : Fin M₀ ≃
      {I : PluckerIdx (r₁ * r₂) s //
        pluckerWeight (blockWeight hn α) (blockWeight hm β) I = μ₀})
    (ω₀ : PluckerIdx (r₁ * r₂) s → K)
    (hω₀_supp : ∀ I, pluckerWeight (blockWeight hn α) (blockWeight hm β) I ≠ μ₀ → ω₀ I = 0)
    (hlevi : ∀ (h₁ : ∀ i : Fin a, GL (Fin (n i)) (AlgebraicClosure K))
       (h₂ : ∀ j : Fin b, GL (Fin (m j)) (AlgebraicClosure K))
       (μ₁ : ∀ i : Fin a, Fin (n i) → ℤ)
       (μ₂ : ∀ j : Fin b, Fin (m j) → ℤ),
       ∃ I : PluckerIdx (r₁ * r₂) s,
         (compoundMatrix s (kronMatrix
           (blockDiagMat hn (fun i ↦ (h₁ i : Matrix _ _ (AlgebraicClosure K))))
           (blockDiagMat hm (fun j ↦ (h₂ j : Matrix _ _ (AlgebraicClosure K))))) *ᵥ
           (algebraMap K (AlgebraicClosure K) ∘ ω₀)) I ≠ 0 ∧
         (q : ℤ) * pluckerWeight
           (fun p ↦ μ₁ ((blockEquiv n hn).symm p).1 ((blockEquiv n hn).symm p).2)
           (fun p ↦ μ₂ ((blockEquiv m hm).symm p).1 ((blockEquiv m hm).symm p).2) I ≤
           (∑ i : Fin a, c i * ∑ x : Fin (n i), μ₁ i x) +
           (∑ j : Fin b, d j * ∑ y : Fin (m j), μ₂ j y)) :
    ∃ (e : ℕ) (f : MvPolynomial (Fin M₀) ℤ),
      0 < e ∧
      MvPolynomial.aeval (fun p : Fin M₀ ↦ ω₀ (eS₀ p).1) f ≠ 0 ∧
      ∀ (t : Kˣ) (h₁ : ∀ i : Fin a, GL (Fin (n i)) K)
        (h₂ : ∀ j : Fin b, GL (Fin (m j)) K) (u : Fin M₀ → K),
        MvPolynomial.aeval
          (fun p : Fin M₀ ↦ (t : K) * ∑ p' : Fin M₀,
            compoundMatrix s (kronMatrix
              (blockDiagMat hn fun i ↦ (h₁ i).val)
              (blockDiagMat hm fun j ↦ (h₂ j).val)) (eS₀ p).1 (eS₀ p').1 * u p') f =
          (t : K) ^ (e * q) *
            (∏ i : Fin a, (h₁ i).val.det ^ ((e : ℤ) * c i)) *
            (∏ j : Fin b, (h₂ j).val.det ^ ((e : ℤ) * d j)) *
            MvPolynomial.aeval u f := by
  let ρ := leviSliceRep.{u} hn hm α β μ₀ q c d eS₀
  let u₀ : Fin M₀ → K := fun p ↦ ω₀ (eS₀ p).1
  let v₀ : Fin (M₀ + 1) → K := Fin.snoc u₀ 1
  have hv₀ : v₀ ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [v₀] using congrFun h0 (Fin.last M₀))
  obtain ⟨P, hP0, hPv₀, hPinv⟩ := exists_int_invariant_poly_of_semistable ρ v₀ hv₀
    (leviSlice_semistable hn hm α β μ₀ q hq c d eS₀ ω₀ hω₀_supp hlevi)
  have hsemi := coeffLastPoly_semiinvariant hn hm α β μ₀ q c d eS₀ P hPinv
  have hscale : ∀ t : Kˣ, MvPolynomial.aeval (fun p ↦ (t : K) * u₀ p) (coeffLastPoly P 0) =
      MvPolynomial.aeval u₀ (coeffLastPoly P 0) := fun t ↦ by
    have h1 := hsemi 0 t (fun _ ↦ 1) (fun _ ↦ 1) u₀
    have h1_u : (fun p : Fin M₀ ↦ (t : K) * ∑ p' : Fin M₀,
        compoundMatrix s (kronMatrix
          (blockDiagMat hn fun i ↦ (1 : GL (Fin (n i)) K).val)
          (blockDiagMat hm fun j ↦ (1 : GL (Fin (m j)) K).val)) (eS₀ p).1 (eS₀ p').1 * u₀ p') =
        fun p : Fin M₀ ↦ (t : K) * u₀ p := by
      funext p
      simp only [Units.val_one, blockDiagMat_one, kronMatrix_one, compoundMatrix_one,
        Matrix.one_apply]
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hp'; have hne : (eS₀ p).1 ≠ (eS₀ p').1 :=
          fun heq ↦ hp' (eS₀.injective (Subtype.ext heq)).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1_u] at h1
    simpa using h1
  have h0_vanish := coeffLastPoly_zero_vanish P u₀ hP0 hscale
  have hsum_ne : ∑ e ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval u₀ (coeffLastPoly P e) ≠ 0 := by
    have h1 := aeval_snoc_eq_sum_coeffLastPoly P u₀ 1
    simp only [one_pow, mul_one] at h1
    rw [← h1]
    exact hPv₀
  obtain ⟨e, _, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 ↦ he_ne (h0 ▸ h0_vanish)
  exact ⟨e, coeffLastPoly P e, he_pos, he_ne, hsemi e⟩

end

end TauCeti.AlgebraicGeometry.KempfFlag
