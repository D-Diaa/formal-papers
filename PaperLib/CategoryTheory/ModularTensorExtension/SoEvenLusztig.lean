module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenQuantum
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Lusztig Bilinear Form, Radical Quotient, and Quasi-$R$ Dual-Basis Identities

Builds the finite-dimensional Lusztig bilinear form `lusztigForm r t ν` on `Word r ν → ℂ`, its
radical `lusztigRad r t ν`, nondegenerate quotient `FQuot r t ν`, and dual-basis lifts
`lusztigBasis` / `lusztigDualBasis`, together with the resolution of the identity modulo
`lusztigRad`, radical closure under reversal, concatenation, skew-derivations, and `rCoprod`,
and the master dual-basis contraction identities powering braiding intertwining and hexagons.
-/

@[expose] public section

namespace CategoryTheory

open scoped BigOperators

/-! ### Degree-`ν` Bilinear Form, Radical, Quotient, and Dual Basis -/

/-- The symmetric Lusztig bilinear form on the finite-dimensional space `Word r ν → ℂ`. -/
noncomputable def lusztigForm (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) :
    LinearMap.BilinForm ℂ (Word r ν → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun f g ↦ ∑ x : Word r ν, ∑ y : Word r ν, f x * g y * lusztigPair r t x.1 y.1)
    (fun f₁ f₂ g ↦ by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c f g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun f g₁ g₂ ↦ by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c f g ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp] lemma lusztigForm_apply (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (f g : Word r ν → ℂ) :
    lusztigForm r t ν f g =
      ∑ x : Word r ν, ∑ y : Word r ν, f x * g y * lusztigPair r t x.1 y.1 := rfl

lemma lusztigForm_single_left (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (x : Word r ν)
    (g : Word r ν → ℂ) :
    lusztigForm r t ν (Pi.single x 1) g = ∑ y : Word r ν, g y * lusztigPair r t x.1 y.1 := by
  rw [lusztigForm_apply, Finset.sum_eq_single x]
  · simp
  · intro a _ hax; simp [Pi.single_eq_of_ne hax]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

lemma lusztigForm_single_right (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (f : Word r ν → ℂ)
    (y : Word r ν) :
    lusztigForm r t ν f (Pi.single y 1) = ∑ x : Word r ν, f x * lusztigPair r t x.1 y.1 := by
  rw [lusztigForm_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hby; simp [Pi.single_eq_of_ne hby]
  · intro hy; exact (hy (Finset.mem_univ y)).elim

lemma lusztigForm_single_single (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (x y : Word r ν) :
    lusztigForm r t ν (Pi.single x 1) (Pi.single y 1) = lusztigPair r t x.1 y.1 := by
  rw [lusztigForm_single_left, Finset.sum_eq_single y]
  · simp
  · intro b _ hby; simp [Pi.single_eq_of_ne hby]
  · intro hy; exact (hy (Finset.mem_univ y)).elim

/-- `lusztigForm r t ν` is symmetric. -/
theorem lusztigForm_isSymm (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) :
    (lusztigForm r t ν).IsSymm := by
  refine ⟨fun f g ↦ ?_⟩
  simp only [lusztigForm_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [lusztigPair_symm]; ring

/-- Radical of the Lusztig bilinear form in degree `ν`. -/
noncomputable def lusztigRad (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) :
    Submodule ℂ (Word r ν → ℂ) :=
  LinearMap.ker (lusztigForm r t ν)

lemma mem_lusztigRad_iff (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (f : Word r ν → ℂ) :
    f ∈ lusztigRad r t ν ↔ ∀ g : Word r ν → ℂ, lusztigForm r t ν f g = 0 := by
  simp only [lusztigRad, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]

lemma mem_lusztigRad_iff_single (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (f : Word r ν → ℂ) :
    f ∈ lusztigRad r t ν ↔ ∀ y : Word r ν, lusztigForm r t ν f (Pi.single y 1) = 0 := by
  rw [mem_lusztigRad_iff]
  constructor
  · intro h y; exact h (Pi.single y 1)
  · intro h g
    have hg : g = ∑ y : Word r ν, g y • Pi.single y (1 : ℂ) := by
      ext z; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hg]
    simp only [map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]

/-- Quotient of degree-`ν` word combinations by the radical of the Lusztig form. -/
abbrev FQuot (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) : Type :=
  (Word r ν → ℂ) ⧸ lusztigRad r t ν

/-- Quotient projection onto `FQuot r t ν`. -/
noncomputable def lusztigMkQ (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) :
    (Word r ν → ℂ) →ₗ[ℂ] FQuot r t ν :=
  (lusztigRad r t ν).mkQ

/-- Induced nondegenerate symmetric bilinear form on `FQuot r t ν`. -/
noncomputable def lusztigQuotForm (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) :
    LinearMap.BilinForm ℂ (FQuot r t ν) :=
  Submodule.liftQ (lusztigRad r t ν)
    (LinearMap.mk₂ ℂ
      (fun f q ↦ Submodule.liftQ (lusztigRad r t ν) (lusztigForm r t ν f)
        (fun g hg ↦ by
          rw [LinearMap.mem_ker, (lusztigForm_isSymm r t ν).eq]
          exact (mem_lusztigRad_iff r t ν g).mp hg f) q)
      (fun f₁ f₂ q ↦ by
        refine Quotient.inductionOn' q fun g ↦ ?_
        change lusztigForm r t ν (f₁ + f₂) g = lusztigForm r t ν f₁ g + lusztigForm r t ν f₂ g
        simp)
      (fun c f q ↦ by
        refine Quotient.inductionOn' q fun g ↦ ?_
        change lusztigForm r t ν (c • f) g = c • lusztigForm r t ν f g
        simp)
      (fun f q₁ q₂ ↦ by simp)
      (fun c f q ↦ by simp))
    (fun f hf ↦ by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro q
      refine Quotient.inductionOn' q fun g ↦ ?_
      change lusztigForm r t ν f g = 0
      exact (mem_lusztigRad_iff r t ν f).mp hf g)

@[simp] lemma lusztigQuotForm_mkQ (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (f g : Word r ν → ℂ) :
    lusztigQuotForm r t ν (lusztigMkQ r t ν f) (lusztigMkQ r t ν g) =
      lusztigForm r t ν f g := rfl

lemma lusztigQuotForm_isSymm (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) :
    (lusztigQuotForm r t ν).IsSymm := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  refine Quotient.inductionOn' q₁ fun f ↦ Quotient.inductionOn' q₂ fun g ↦ ?_
  exact (lusztigForm_isSymm r t ν).eq f g

lemma lusztigQuotForm_nondegenerate (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) :
    (lusztigQuotForm r t ν).Nondegenerate := by
  have hsep : (lusztigQuotForm r t ν).SeparatingLeft := by
    intro q hq
    refine Quotient.inductionOn' q (fun f hf ↦ ?_) hq
    change lusztigMkQ r t ν f = 0
    rw [lusztigMkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_lusztigRad_iff]
    intro g
    exact hf (lusztigMkQ r t ν g)
  refine ⟨hsep, fun q hq ↦ hsep q fun q' ↦ ?_⟩
  rw [(lusztigQuotForm_isSymm r t ν).eq]
  exact hq q'

/-- Dimension of the nondegenerate quotient `FQuot r t ν`. -/
noncomputable def lusztigRank (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) : ℕ :=
  Module.finrank ℂ (FQuot r t ν)

/-- Basis of `FQuot r t ν` indexed by `Fin (lusztigRank r t ν)`. -/
noncomputable def lusztigQuotBasis (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) :
    Module.Basis (Fin (lusztigRank r t ν)) ℂ (FQuot r t ν) :=
  Module.finBasis ℂ (FQuot r t ν)

/-- Dual basis of `FQuot r t ν` with respect to `lusztigQuotForm r t ν`. -/
noncomputable def lusztigQuotDualBasis (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) :
    Module.Basis (Fin (lusztigRank r t ν)) ℂ (FQuot r t ν) :=
  (lusztigQuotForm r t ν).dualBasis (lusztigQuotForm_nondegenerate r t ν)
    (lusztigQuotBasis r t ν)

/-- Chosen representative lifts of `lusztigQuotBasis r t ν` to `Word r ν → ℂ`. -/
noncomputable def lusztigBasis (r : ℕ) (t : ℝ) (ν : Fin r → ℕ)
    (k : Fin (lusztigRank r t ν)) : Word r ν → ℂ :=
  Quotient.out (lusztigQuotBasis r t ν k)

/-- Chosen representative lifts of `lusztigQuotDualBasis r t ν` to `Word r ν → ℂ`. -/
noncomputable def lusztigDualBasis (r : ℕ) (t : ℝ) (ν : Fin r → ℕ)
    (k : Fin (lusztigRank r t ν)) : Word r ν → ℂ :=
  Quotient.out (lusztigQuotDualBasis r t ν k)

lemma lusztigMkQ_basis (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (k : Fin (lusztigRank r t ν)) :
    lusztigMkQ r t ν (lusztigBasis r t ν k) = lusztigQuotBasis r t ν k :=
  Quotient.out_eq _

lemma lusztigMkQ_dualBasis (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (k : Fin (lusztigRank r t ν)) :
    lusztigMkQ r t ν (lusztigDualBasis r t ν k) = lusztigQuotDualBasis r t ν k :=
  Quotient.out_eq _

/-- Biorthogonality of `lusztigBasis` and `lusztigDualBasis`. -/
theorem lusztigForm_basis_dualBasis (r : ℕ) (t : ℝ) (ν : Fin r → ℕ)
    (k l : Fin (lusztigRank r t ν)) :
    lusztigForm r t ν (lusztigBasis r t ν k) (lusztigDualBasis r t ν l) =
      if k = l then 1 else 0 := by
  rw [← lusztigQuotForm_mkQ, lusztigMkQ_basis, lusztigMkQ_dualBasis]
  exact LinearMap.BilinForm.apply_dualBasis_right (lusztigQuotForm_nondegenerate r t ν)
    (lusztigQuotForm_isSymm r t ν) (lusztigQuotBasis r t ν) k l

/-- Resolution of the identity modulo `lusztigRad` in the primal basis. -/
theorem sub_sum_lusztigBasis_mem_rad (r : ℕ) (t : ℝ) (ν : Fin r → ℕ)
    (f : Word r ν → ℂ) :
    f - ∑ k : Fin (lusztigRank r t ν),
      lusztigForm r t ν f (lusztigDualBasis r t ν k) • lusztigBasis r t ν k ∈
      lusztigRad r t ν := by
  have hmk : lusztigMkQ r t ν (f - ∑ k, lusztigForm r t ν f (lusztigDualBasis r t ν k) •
      lusztigBasis r t ν k) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    have hb := (lusztigQuotForm r t ν).dualBasis_dualBasis
      (lusztigQuotForm_nondegenerate r t ν) (lusztigQuotForm_isSymm r t ν)
      (lusztigQuotBasis r t ν)
    have hrepr := (lusztigQuotBasis r t ν).sum_repr (lusztigMkQ r t ν f)
    conv_lhs => rw [← hrepr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, lusztigMkQ_basis, ← lusztigQuotForm_mkQ, lusztigMkQ_dualBasis]
    congr 1
    conv_lhs => rw [← hb]
    exact LinearMap.BilinForm.dualBasis_repr_apply (lusztigQuotForm_nondegenerate r t ν)
      (lusztigQuotDualBasis r t ν) (lusztigMkQ r t ν f) k
  rw [lusztigMkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
  exact hmk

/-- Resolution of the identity modulo `lusztigRad` in the dual basis. -/
theorem sub_sum_lusztigDualBasis_mem_rad (r : ℕ) (t : ℝ) (ν : Fin r → ℕ)
    (f : Word r ν → ℂ) :
    f - ∑ k : Fin (lusztigRank r t ν),
      lusztigForm r t ν (lusztigBasis r t ν k) f • lusztigDualBasis r t ν k ∈
      lusztigRad r t ν := by
  have hmk : lusztigMkQ r t ν (f - ∑ k, lusztigForm r t ν (lusztigBasis r t ν k) f •
      lusztigDualBasis r t ν k) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    have hrepr := (lusztigQuotDualBasis r t ν).sum_repr (lusztigMkQ r t ν f)
    conv_lhs => rw [← hrepr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, lusztigMkQ_dualBasis, (lusztigForm_isSymm r t ν).eq,
      ← lusztigQuotForm_mkQ, lusztigMkQ_basis]
    congr 1
    exact LinearMap.BilinForm.dualBasis_repr_apply (lusztigQuotForm_nondegenerate r t ν)
      (lusztigQuotBasis r t ν) (lusztigMkQ r t ν f) k
  rw [lusztigMkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
  exact hmk

/-- Any linear map vanishing on `lusztigRad r t ν` expands in `lusztigBasis`. -/
theorem map_eq_sum_lusztigBasis {r : ℕ} {t : ℝ} {ν : Fin r → ℕ}
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (φ : (Word r ν → ℂ) →ₗ[ℂ] A) (hφ : ∀ g ∈ lusztigRad r t ν, φ g = 0)
    (f : Word r ν → ℂ) :
    φ f = ∑ k : Fin (lusztigRank r t ν),
      lusztigForm r t ν f (lusztigDualBasis r t ν k) • φ (lusztigBasis r t ν k) := by
  have h := hφ _ (sub_sum_lusztigBasis_mem_rad r t ν f)
  rw [map_sub, map_sum, sub_eq_zero] at h
  simpa only [map_smul] using h

/-- Any linear map vanishing on `lusztigRad r t ν` expands in `lusztigDualBasis`. -/
theorem map_eq_sum_lusztigDualBasis {r : ℕ} {t : ℝ} {ν : Fin r → ℕ}
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (φ : (Word r ν → ℂ) →ₗ[ℂ] A) (hφ : ∀ g ∈ lusztigRad r t ν, φ g = 0)
    (f : Word r ν → ℂ) :
    φ f = ∑ k : Fin (lusztigRank r t ν),
      lusztigForm r t ν (lusztigBasis r t ν k) f • φ (lusztigDualBasis r t ν k) := by
  have h := hφ _ (sub_sum_lusztigDualBasis_mem_rad r t ν f)
  rw [map_sub, map_sum, sub_eq_zero] at h
  simpa only [map_smul] using h

/-! ### Word Multiplication, Reversal, Derivations, and Master Dual-Basis Identities -/

/-- Concatenation product on degree-graded word functions. -/
noncomputable def wordMul {r : ℕ} {ν₁ ν₂ ν : Fin r → ℕ} (_hν : ν₁ + ν₂ = ν)
    (f : Word r ν₁ → ℂ) (g : Word r ν₂ → ℂ) (w : Word r ν) : ℂ :=
  ∑ x : Word r ν₁, ∑ y : Word r ν₂, if x.1 ++ y.1 = w.1 then f x * g y else 0

lemma wordMul_apply {r : ℕ} {ν₁ ν₂ ν : Fin r → ℕ} (hν : ν₁ + ν₂ = ν)
    (f : Word r ν₁ → ℂ) (g : Word r ν₂ → ℂ) (w : Word r ν) :
    wordMul hν f g w =
      ∑ x : Word r ν₁, ∑ y : Word r ν₂, if x.1 ++ y.1 = w.1 then f x * g y else 0 := rfl

/-- Reversal operator on degree-`ν` word functions. -/
def wordRev {r : ℕ} {ν : Fin r → ℕ} (f : Word r ν → ℂ) (w : Word r ν) : ℂ :=
  f (reverseWord w)

@[simp] lemma wordRev_apply {r : ℕ} {ν : Fin r → ℕ} (f : Word r ν → ℂ) (w : Word r ν) :
    wordRev f w = f (reverseWord w) := rfl

/-- Left skew-derivation operator on degree-graded word functions. -/
noncomputable def leftDerivMap (r : ℕ) (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (f : Word r ν' → ℂ) (x : Word r ν) : ℂ :=
  ∑ w : Word r ν', f w * leftDeriv r t i w.1 x.1

lemma leftDerivMap_apply (r : ℕ) (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (f : Word r ν' → ℂ) (x : Word r ν) :
    leftDerivMap r t i f x = ∑ w : Word r ν', f w * leftDeriv r t i w.1 x.1 := rfl

/-- Right skew-derivation operator on degree-graded word functions. -/
noncomputable def rightDerivMap (r : ℕ) (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (f : Word r ν' → ℂ) (x : Word r ν) : ℂ :=
  ∑ w : Word r ν', f w * rightDeriv r t i w.1 x.1

lemma rightDerivMap_apply (r : ℕ) (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (f : Word r ν' → ℂ) (x : Word r ν) :
    rightDerivMap r t i f x = ∑ w : Word r ν', f w * rightDeriv r t i w.1 x.1 := rfl

/-- Exact pairing formula for `wordMul` against `lusztigForm`. -/
theorem lusztigForm_wordMul {r : ℕ} (t : ℝ) {ν₁ ν₂ ν : Fin r → ℕ} (hν : ν₁ + ν₂ = ν)
    (f : Word r ν₁ → ℂ) (g : Word r ν₂ → ℂ) (h : Word r ν → ℂ) :
    lusztigForm r t ν (wordMul hν f g) h =
      ∑ z : Word r ν, ∑ a : Word r ν₁, ∑ b : Word r ν₂,
        h z * rCoprod r t z.1 (a.1, b.1) *
          lusztigForm r t ν₁ f (Pi.single a 1) *
          lusztigForm r t ν₂ g (Pi.single b 1) := by
  have h1 : lusztigForm r t ν (wordMul hν f g) h =
      ∑ x : Word r ν₁, ∑ y : Word r ν₂, ∑ z : Word r ν,
        f x * g y * h z * lusztigPair r t (x.1 ++ y.1) z.1 := by
    rw [lusztigForm_apply]
    simp only [wordMul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : ∀ z : Word r ν,
        (∑ w : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
          (if x.1 ++ y.1 = w.1 then f x * g y else 0) * h z * lusztigPair r t w.1 z.1) =
        ∑ x : Word r ν₁, ∑ y : Word r ν₂,
          f x * g y * h z * lusztigPair r t (x.1 ++ y.1) z.1 := by
      intro z
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      let xy : Word r ν := ⟨x.1 ++ y.1, by rw [wordDeg_append, x.2, y.2, hν]⟩
      rw [Finset.sum_eq_single xy]
      · simp [xy]
      · intro w _ hne
        have hne' : x.1 ++ y.1 ≠ w.1 := fun heq ↦ hne (Subtype.ext heq.symm)
        simp [hne']
      · intro h'; exact (h' (Finset.mem_univ xy)).elim
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
  rw [h1]
  have h2 : ∀ (x : Word r ν₁) (y : Word r ν₂) (z : Word r ν),
      lusztigPair r t (x.1 ++ y.1) z.1 =
        ∑ a : Word r ν₁, ∑ b : Word r ν₂,
          rCoprod r t z.1 (a.1, b.1) * lusztigPair r t x.1 a.1 * lusztigPair r t y.1 b.1 := by
    intro x y z
    rw [lusztigPair_append, Finsupp.sum]
    rw [← Finset.sum_product']
    have hfilt : (∑ p ∈ (rCoprod r t z.1).support,
          rCoprod r t z.1 p * lusztigPair r t x.1 p.1 * lusztigPair r t y.1 p.2) =
        ∑ p ∈ (rCoprod r t z.1).support.filter (fun p ↦ wordDeg p.1 = ν₁ ∧ wordDeg p.2 = ν₂),
          rCoprod r t z.1 p * lusztigPair r t x.1 p.1 * lusztigPair r t y.1 p.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : wordDeg p.1 = ν₁ ∧ wordDeg p.2 = ν₂
      · simp [hp]
      · simp only [hp, ↓reduceIte]
        by_cases hp1 : wordDeg p.1 = ν₁
        · have hp2 : wordDeg y.1 ≠ wordDeg p.2 := by rw [y.2]; exact fun heq ↦ hp ⟨hp1, heq.symm⟩
          rw [lusztigPair_eq_zero_of_ne_deg hp2, mul_zero]
        · have hp1' : wordDeg x.1 ≠ wordDeg p.1 := by rw [x.2]; exact Ne.symm hp1
          rw [lusztigPair_eq_zero_of_ne_deg hp1', mul_zero, zero_mul]
    rw [hfilt]
    symm
    refine Finset.sum_bij_ne_zero (fun ab _ _ ↦ (ab.1.1, ab.2.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ _ hnz
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, a.2, b.2⟩
      intro hz; apply hnz; simp [hz]
    · intro ⟨a₁, b₁⟩ _ _ ⟨a₂, b₂⟩ _ _ heq
      exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2)
    · intro ⟨p₁, p₂⟩ hp hnz
      rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
      exact ⟨(⟨p₁, h1⟩, ⟨p₂, h2⟩), Finset.mem_univ _, hnz, rfl⟩
    · intro _ _ _; rfl
  simp_rw [h2]
  have hinner : ∀ (z : Word r ν) (a : Word r ν₁) (b : Word r ν₂),
      h z * rCoprod r t z.1 (a.1, b.1) * lusztigForm r t ν₁ f (Pi.single a 1) *
        lusztigForm r t ν₂ g (Pi.single b 1) =
      ∑ x : Word r ν₁, ∑ y : Word r ν₂,
        f x * g y * h z *
          (rCoprod r t z.1 (a.1, b.1) * lusztigPair r t x.1 a.1 * lusztigPair r t y.1 b.1) := by
    intro z a b
    rw [lusztigForm_single_right, lusztigForm_single_right, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext y
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  simp_rw [hinner]
  calc ∑ x : Word r ν₁, ∑ y : Word r ν₂, ∑ z : Word r ν,
        f x * g y * h z * ∑ a : Word r ν₁, ∑ b : Word r ν₂,
          rCoprod r t z.1 (a.1, b.1) * lusztigPair r t x.1 a.1 * lusztigPair r t y.1 b.1
      = ∑ x : Word r ν₁, ∑ y : Word r ν₂, ∑ z : Word r ν,
        ∑ a : Word r ν₁, ∑ b : Word r ν₂,
          f x * g y * h z *
            (rCoprod r t z.1 (a.1, b.1) * lusztigPair r t x.1 a.1 *
              lusztigPair r t y.1 b.1) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
            Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    _ = ∑ z : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
        ∑ a : Word r ν₁, ∑ b : Word r ν₂,
          f x * g y * h z *
            (rCoprod r t z.1 (a.1, b.1) * lusztigPair r t x.1 a.1 *
              lusztigPair r t y.1 b.1) := by
          conv_lhs =>
            arg 2; ext x
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
    _ = ∑ z : Word r ν, ∑ a : Word r ν₁, ∑ b : Word r ν₂,
        ∑ x : Word r ν₁, ∑ y : Word r ν₂,
          f x * g y * h z *
            (rCoprod r t z.1 (a.1, b.1) * lusztigPair r t x.1 a.1 *
              lusztigPair r t y.1 b.1) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          conv_lhs =>
            arg 2; ext x
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          conv_lhs =>
            arg 2; ext x
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]

/-- Left-multiplication by a singleton word is adjoint to `(qDiff t)⁻¹ • leftDerivMap`. -/
theorem lusztigForm_wordMul_singleton_left {r : ℕ} (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : Pi.single i 1 + ν = ν')
    (f : Word r ν → ℂ) (g : Word r ν' → ℂ) :
    lusztigForm r t ν' (wordMul hν (Pi.single (singletonWord i) 1) f) g =
      (qDiff t)⁻¹ * lusztigForm r t ν f (leftDerivMap r t i g) := by
  rw [lusztigForm_wordMul]
  have hsing : ∀ (a : Word r (Pi.single i 1)),
      lusztigForm r t (Pi.single i 1) (Pi.single (singletonWord i) 1) (Pi.single a 1) =
        (qDiff t)⁻¹ := by
    intro a
    rw [word_single_eq_singleton i a, lusztigForm_single_single]
    change lusztigPair r t [i] [i] = (qDiff t)⁻¹
    simp [lusztigPair_singleton]
  have hsum : ∀ (z : Word r ν'),
      (∑ a : Word r (Pi.single i 1), ∑ b : Word r ν,
        g z * rCoprod r t z.1 (a.1, b.1) *
          lusztigForm r t (Pi.single i 1) (Pi.single (singletonWord i) 1) (Pi.single a 1) *
          lusztigForm r t ν f (Pi.single b 1)) =
      (qDiff t)⁻¹ * ∑ b : Word r ν,
        g z * leftDeriv r t i z.1 b.1 * lusztigForm r t ν f (Pi.single b 1) := by
    intro z
    rw [Finset.sum_eq_single (singletonWord i)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hsing, singletonWord_val, rCoprod_apply_singleton_left]; ring
    · intro a _ ha; exact (ha (word_single_eq_singleton i a)).elim
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  simp_rw [hsum, ← Finset.mul_sum]
  congr 1
  rw [lusztigForm_apply]
  simp only [leftDerivMap, lusztigForm_single_right]
  have hrhs : (∑ x : Word r ν, ∑ b : Word r ν,
        f x * (∑ z : Word r ν', g z * leftDeriv r t i z.1 b.1) * lusztigPair r t x.1 b.1) =
      ∑ z : Word r ν', ∑ b : Word r ν,
        g z * leftDeriv r t i z.1 b.1 * ∑ x : Word r ν, f x * lusztigPair r t x.1 b.1 := by
    have h1 : ∀ x b : Word r ν,
        f x * (∑ z : Word r ν', g z * leftDeriv r t i z.1 b.1) * lusztigPair r t x.1 b.1 =
        ∑ z : Word r ν', g z * leftDeriv r t i z.1 b.1 * (f x * lusztigPair r t x.1 b.1) := by
      intro x b
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    simp_rw [h1]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
  exact hrhs.symm

/-- Right-multiplication by a singleton word is adjoint to `(qDiff t)⁻¹ • rightDerivMap`. -/
theorem lusztigForm_wordMul_singleton_right {r : ℕ} (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : ν + Pi.single i 1 = ν')
    (f : Word r ν → ℂ) (g : Word r ν' → ℂ) :
    lusztigForm r t ν' (wordMul hν f (Pi.single (singletonWord i) 1)) g =
      (qDiff t)⁻¹ * lusztigForm r t ν f (rightDerivMap r t i g) := by
  rw [lusztigForm_wordMul]
  have hsing : ∀ (b : Word r (Pi.single i 1)),
      lusztigForm r t (Pi.single i 1) (Pi.single (singletonWord i) 1) (Pi.single b 1) =
        (qDiff t)⁻¹ := by
    intro b
    rw [word_single_eq_singleton i b, lusztigForm_single_single]
    change lusztigPair r t [i] [i] = (qDiff t)⁻¹
    simp [lusztigPair_singleton]
  have hsum : ∀ (z : Word r ν'),
      (∑ a : Word r ν, ∑ b : Word r (Pi.single i 1),
        g z * rCoprod r t z.1 (a.1, b.1) *
          lusztigForm r t ν f (Pi.single a 1) *
          lusztigForm r t (Pi.single i 1) (Pi.single (singletonWord i) 1) (Pi.single b 1)) =
      (qDiff t)⁻¹ * ∑ a : Word r ν,
        g z * rightDeriv r t i z.1 a.1 * lusztigForm r t ν f (Pi.single a 1) := by
    intro z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (singletonWord i)]
    · rw [hsing, singletonWord_val, rCoprod_apply_singleton_right]; ring
    · intro b _ hb; exact (hb (word_single_eq_singleton i b)).elim
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  simp_rw [hsum, ← Finset.mul_sum]
  congr 1
  rw [lusztigForm_apply]
  simp only [rightDerivMap, lusztigForm_single_right]
  have hrhs : (∑ x : Word r ν, ∑ a : Word r ν,
        f x * (∑ z : Word r ν', g z * rightDeriv r t i z.1 a.1) * lusztigPair r t x.1 a.1) =
      ∑ z : Word r ν', ∑ a : Word r ν,
        g z * rightDeriv r t i z.1 a.1 * ∑ x : Word r ν, f x * lusztigPair r t x.1 a.1 := by
    have h1 : ∀ x a : Word r ν,
        f x * (∑ z : Word r ν', g z * rightDeriv r t i z.1 a.1) * lusztigPair r t x.1 a.1 =
        ∑ z : Word r ν', g z * rightDeriv r t i z.1 a.1 * (f x * lusztigPair r t x.1 a.1) := by
      intro x a
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    simp_rw [h1]
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  exact hrhs.symm

/-- `wordRev` preserves `lusztigForm`. -/
theorem lusztigForm_wordRev (r : ℕ) (t : ℝ) (ν : Fin r → ℕ) (f g : Word r ν → ℂ) :
    lusztigForm r t ν (wordRev f) (wordRev g) = lusztigForm r t ν f g := by
  simp only [lusztigForm_apply, wordRev]
  let e : Word r ν ≃ Word r ν :=
    ⟨reverseWord, reverseWord, reverseWord_reverseWord, reverseWord_reverseWord⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, reverseWord_reverseWord]
  rw [show (reverseWord x).1 = x.1.reverse from rfl,
    show (reverseWord y).1 = y.1.reverse from rfl, lusztigPair_reverse]

/-- Reversal preserves `lusztigRad`. -/
theorem wordRev_mem_lusztigRad {r : ℕ} {t : ℝ} {ν : Fin r → ℕ} {f : Word r ν → ℂ}
    (hf : f ∈ lusztigRad r t ν) : wordRev f ∈ lusztigRad r t ν := by
  rw [mem_lusztigRad_iff] at hf ⊢
  intro g
  have hrev : g = wordRev (wordRev g) := by
    ext w; simp [wordRev]
  conv_lhs => rw [hrev]
  rw [lusztigForm_wordRev]
  exact hf (wordRev g)

/-- Left multiplication preserves `lusztigRad`. -/
theorem wordMul_mem_lusztigRad_left {r : ℕ} {t : ℝ} {ν₁ ν₂ ν : Fin r → ℕ} (hν : ν₁ + ν₂ = ν)
    {f : Word r ν₁ → ℂ} (hf : f ∈ lusztigRad r t ν₁) (g : Word r ν₂ → ℂ) :
    wordMul hν f g ∈ lusztigRad r t ν := by
  rw [mem_lusztigRad_iff] at hf ⊢
  intro h
  rw [lusztigForm_wordMul]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun a _ ↦
    Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [hf (Pi.single a 1), mul_zero, zero_mul]

/-- Right multiplication preserves `lusztigRad`. -/
theorem wordMul_mem_lusztigRad_right {r : ℕ} {t : ℝ} {ν₁ ν₂ ν : Fin r → ℕ} (hν : ν₁ + ν₂ = ν)
    (f : Word r ν₁ → ℂ) {g : Word r ν₂ → ℂ} (hg : g ∈ lusztigRad r t ν₂) :
    wordMul hν f g ∈ lusztigRad r t ν := by
  rw [mem_lusztigRad_iff] at hg ⊢
  intro h
  rw [lusztigForm_wordMul]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun b _ ↦ ?_
  rw [hg (Pi.single b 1), mul_zero]

/-- `leftDerivMap` preserves `lusztigRad` whenever `qDiff t ≠ 0`. -/
theorem leftDerivMap_mem_lusztigRad {r : ℕ} {t : ℝ} (ht : qDiff t ≠ 0) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : Pi.single i 1 + ν = ν')
    {g : Word r ν' → ℂ} (hg : g ∈ lusztigRad r t ν') :
    leftDerivMap r t i g ∈ lusztigRad r t ν := by
  rw [mem_lusztigRad_iff] at hg ⊢
  intro f
  rw [(lusztigForm_isSymm r t ν).eq]
  have h := lusztigForm_wordMul_singleton_left t i hν f g
  rw [(lusztigForm_isSymm r t ν').eq, hg] at h
  have hinv : (qDiff t)⁻¹ ≠ 0 := inv_ne_zero ht
  exact (mul_eq_zero.mp h.symm).resolve_left hinv

/-- `rightDerivMap` preserves `lusztigRad` whenever `qDiff t ≠ 0`. -/
theorem rightDerivMap_mem_lusztigRad {r : ℕ} {t : ℝ} (ht : qDiff t ≠ 0) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : ν + Pi.single i 1 = ν')
    {g : Word r ν' → ℂ} (hg : g ∈ lusztigRad r t ν') :
    rightDerivMap r t i g ∈ lusztigRad r t ν := by
  rw [mem_lusztigRad_iff] at hg ⊢
  intro f
  rw [(lusztigForm_isSymm r t ν).eq]
  have h := lusztigForm_wordMul_singleton_right t i hν f g
  rw [(lusztigForm_isSymm r t ν').eq, hg] at h
  have hinv : (qDiff t)⁻¹ ≠ 0 := inv_ne_zero ht
  exact (mul_eq_zero.mp h.symm).resolve_left hinv

private lemma sum_sum_swap4 {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Radical vanishing under `rCoprod`: for any `f ∈ lusztigRad r t ν` and any bilinear map `M`
vanishing on `lusztigRad` in both arguments, contracting `rCoprod f` against `M` vanishes. -/
theorem rCoprod_sum_eq_zero_of_mem_lusztigRad {r : ℕ} {t : ℝ} {ν₁ ν₂ ν : Fin r → ℕ}
    (hν : ν₁ + ν₂ = ν) {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : (Word r ν₁ → ℂ) →ₗ[ℂ] (Word r ν₂ → ℂ) →ₗ[ℂ] A)
    (hM₁ : ∀ u ∈ lusztigRad r t ν₁, ∀ v, M u v = 0)
    (hM₂ : ∀ u, ∀ v ∈ lusztigRad r t ν₂, M u v = 0)
    {f : Word r ν → ℂ} (hf : f ∈ lusztigRad r t ν) :
    ∑ w : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
      (f w * rCoprod r t w.1 (x.1, y.1)) • M (Pi.single x 1) (Pi.single y 1) = 0 := by
  have hMexp : ∀ (x : Word r ν₁) (y : Word r ν₂),
      M (Pi.single x 1) (Pi.single y 1) =
        ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
          (lusztigForm r t ν₁ (Pi.single x 1) (lusztigDualBasis r t ν₁ k) *
            lusztigForm r t ν₂ (Pi.single y 1) (lusztigDualBasis r t ν₂ l)) •
            M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l) := by
    intro x y
    have h1 := map_eq_sum_lusztigBasis (M.flip (Pi.single y 1))
      (fun u hu ↦ hM₁ u hu (Pi.single y 1)) (Pi.single x 1)
    simp only [LinearMap.flip_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_eq_sum_lusztigBasis (M (lusztigBasis r t ν₁ k)) (hM₂ _) (Pi.single y 1),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]
  simp_rw [hMexp, Finset.smul_sum, smul_smul]
  have hpull : (∑ w : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
        ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
          (f w * rCoprod r t w.1 (x.1, y.1) *
            (lusztigForm r t ν₁ (Pi.single x 1) (lusztigDualBasis r t ν₁ k) *
              lusztigForm r t ν₂ (Pi.single y 1) (lusztigDualBasis r t ν₂ l))) •
            M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l)) =
      ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
        (∑ w : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
          f w * rCoprod r t w.1 (x.1, y.1) *
            lusztigForm r t ν₁ (lusztigDualBasis r t ν₁ k) (Pi.single x 1) *
            lusztigForm r t ν₂ (lusztigDualBasis r t ν₂ l) (Pi.single y 1)) •
          M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l) := by
    have hswap1 : ∀ w : Word r ν,
        (∑ x : Word r ν₁, ∑ y : Word r ν₂,
          ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
            (f w * rCoprod r t w.1 (x.1, y.1) *
              (lusztigForm r t ν₁ (Pi.single x 1) (lusztigDualBasis r t ν₁ k) *
                lusztigForm r t ν₂ (Pi.single y 1) (lusztigDualBasis r t ν₂ l))) •
              M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l)) =
        ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
          ∑ x : Word r ν₁, ∑ y : Word r ν₂,
            (f w * rCoprod r t w.1 (x.1, y.1) *
              lusztigForm r t ν₁ (lusztigDualBasis r t ν₁ k) (Pi.single x 1) *
              lusztigForm r t ν₂ (lusztigDualBasis r t ν₂ l) (Pi.single y 1)) •
              M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l) := by
      intro w
      rw [sum_sum_swap4]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [(lusztigForm_isSymm r t ν₁).eq (Pi.single x 1),
        (lusztigForm_isSymm r t ν₂).eq (Pi.single y 1)]
      congr 1; ring
    simp_rw [hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_smul.symm
  rw [hpull]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← lusztigForm_wordMul t hν, (lusztigForm_isSymm r t ν).eq,
    (mem_lusztigRad_iff r t ν f).mp hf, zero_smul]

/-- Degree-`0` dual-basis contraction evaluates to the empty word. -/
theorem sum_lusztigBasis_zero {r : ℕ} (t : ℝ) {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : (Word r 0 → ℂ) →ₗ[ℂ] (Word r 0 → ℂ) →ₗ[ℂ] A)
    (hM₁ : ∀ u ∈ lusztigRad r t 0, ∀ v, M u v = 0) :
    ∑ k : Fin (lusztigRank r t 0),
      M (lusztigBasis r t 0 k) (lusztigDualBasis r t 0 k) =
      M (Pi.single (nilWord r) 1) (Pi.single (nilWord r) 1) := by
  have hexp : ∀ g : Word r 0 → ℂ, g = g (nilWord r) • Pi.single (nilWord r) (1 : ℂ) := by
    intro g; ext w; rw [word_zero_eq_nil w]; simp
  have hform : ∀ g : Word r 0 → ℂ,
      lusztigForm r t 0 (Pi.single (nilWord r) 1) g = g (nilWord r) := by
    intro g
    rw [lusztigForm_single_left, Finset.sum_eq_single (nilWord r)]
    · simp [nilWord_val]
    · intro b _ hb; exact (hb (word_zero_eq_nil b)).elim
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have h1 := map_eq_sum_lusztigBasis (M.flip (Pi.single (nilWord r) 1))
    (fun u hu ↦ hM₁ u hu _) (Pi.single (nilWord r) 1)
  simp only [LinearMap.flip_apply, hform] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [hexp (lusztigDualBasis r t 0 k)]
  rw [map_smul]

/-- Degree-`α_i` dual-basis contraction evaluates to `qDiff t` times the singleton word. -/
theorem sum_lusztigBasis_single {r : ℕ} {t : ℝ} (ht : qDiff t ≠ 0) (i : Fin r)
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : (Word r (Pi.single i 1) → ℂ) →ₗ[ℂ] (Word r (Pi.single i 1) → ℂ) →ₗ[ℂ] A)
    (hM₁ : ∀ u ∈ lusztigRad r t (Pi.single i 1), ∀ v, M u v = 0) :
    ∑ k : Fin (lusztigRank r t (Pi.single i 1)),
      M (lusztigBasis r t (Pi.single i 1) k) (lusztigDualBasis r t (Pi.single i 1) k) =
      qDiff t • M (Pi.single (singletonWord i) 1) (Pi.single (singletonWord i) 1) := by
  have hexp : ∀ g : Word r (Pi.single i 1) → ℂ,
      g = g (singletonWord i) • Pi.single (singletonWord i) (1 : ℂ) := by
    intro g; ext w; rw [word_single_eq_singleton i w]; simp
  have hform : ∀ g : Word r (Pi.single i 1) → ℂ,
      lusztigForm r t (Pi.single i 1) (Pi.single (singletonWord i) 1) g =
        g (singletonWord i) * (qDiff t)⁻¹ := by
    intro g
    rw [lusztigForm_single_left, Finset.sum_eq_single (singletonWord i)]
    · simp [singletonWord_val, lusztigPair_singleton]
    · intro b _ hb; exact (hb (word_single_eq_singleton i b)).elim
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have h1 := map_eq_sum_lusztigBasis (M.flip (Pi.single (singletonWord i) 1))
    (fun u hu ↦ hM₁ u hu _) (Pi.single (singletonWord i) 1)
  simp only [LinearMap.flip_apply, hform] at h1
  rw [h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [hexp (lusztigDualBasis r t (Pi.single i 1) k)]
  rw [map_smul, smul_smul]
  congr 1
  field_simp [ht]

/-- Dual-basis identity for `leftDerivMap` in the second factor (used for $E_i$ intertwining). -/
theorem sum_lusztigBasis_leftDeriv_right {r : ℕ} (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : Pi.single i 1 + ν = ν')
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : (Word r ν' → ℂ) →ₗ[ℂ] (Word r ν → ℂ) →ₗ[ℂ] A)
    (hM₁ : ∀ u ∈ lusztigRad r t ν', ∀ v, M u v = 0)
    (hM₂ : ∀ u, ∀ v ∈ lusztigRad r t ν, M u v = 0) :
    ∑ m : Fin (lusztigRank r t ν'),
      M (lusztigBasis r t ν' m) ((qDiff t)⁻¹ • leftDerivMap r t i (lusztigDualBasis r t ν' m)) =
      ∑ k : Fin (lusztigRank r t ν),
        M (wordMul hν (Pi.single (singletonWord i) 1) (lusztigBasis r t ν k))
          (lusztigDualBasis r t ν k) := by
  have hexp : ∀ m : Fin (lusztigRank r t ν'),
      M (lusztigBasis r t ν' m) ((qDiff t)⁻¹ • leftDerivMap r t i (lusztigDualBasis r t ν' m)) =
        ∑ k : Fin (lusztigRank r t ν),
          lusztigForm r t ν'
            (wordMul hν (Pi.single (singletonWord i) 1) (lusztigBasis r t ν k))
            (lusztigDualBasis r t ν' m) •
            M (lusztigBasis r t ν' m) (lusztigDualBasis r t ν k) := by
    intro m
    rw [map_eq_sum_lusztigDualBasis (M (lusztigBasis r t ν' m)) (hM₂ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← lusztigForm_wordMul_singleton_left t i hν]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 := map_eq_sum_lusztigBasis (M.flip (lusztigDualBasis r t ν k))
    (fun u hu ↦ hM₁ u hu _)
    (wordMul hν (Pi.single (singletonWord i) 1) (lusztigBasis r t ν k))
  simpa only [LinearMap.flip_apply] using h2.symm

/-- Dual-basis identity for `rightDerivMap` in the second factor (used for $E_i$ intertwining). -/
theorem sum_lusztigBasis_rightDeriv_right {r : ℕ} (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : ν + Pi.single i 1 = ν')
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : (Word r ν' → ℂ) →ₗ[ℂ] (Word r ν → ℂ) →ₗ[ℂ] A)
    (hM₁ : ∀ u ∈ lusztigRad r t ν', ∀ v, M u v = 0)
    (hM₂ : ∀ u, ∀ v ∈ lusztigRad r t ν, M u v = 0) :
    ∑ m : Fin (lusztigRank r t ν'),
      M (lusztigBasis r t ν' m) ((qDiff t)⁻¹ • rightDerivMap r t i (lusztigDualBasis r t ν' m)) =
      ∑ k : Fin (lusztigRank r t ν),
        M (wordMul hν (lusztigBasis r t ν k) (Pi.single (singletonWord i) 1))
          (lusztigDualBasis r t ν k) := by
  have hexp : ∀ m : Fin (lusztigRank r t ν'),
      M (lusztigBasis r t ν' m) ((qDiff t)⁻¹ • rightDerivMap r t i (lusztigDualBasis r t ν' m)) =
        ∑ k : Fin (lusztigRank r t ν),
          lusztigForm r t ν'
            (wordMul hν (lusztigBasis r t ν k) (Pi.single (singletonWord i) 1))
            (lusztigDualBasis r t ν' m) •
            M (lusztigBasis r t ν' m) (lusztigDualBasis r t ν k) := by
    intro m
    rw [map_eq_sum_lusztigDualBasis (M (lusztigBasis r t ν' m)) (hM₂ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← lusztigForm_wordMul_singleton_right t i hν]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 := map_eq_sum_lusztigBasis (M.flip (lusztigDualBasis r t ν k))
    (fun u hu ↦ hM₁ u hu _)
    (wordMul hν (lusztigBasis r t ν k) (Pi.single (singletonWord i) 1))
  simpa only [LinearMap.flip_apply] using h2.symm

/-- Dual-basis identity for `leftDerivMap` in the first factor (used for $F_i$ intertwining). -/
theorem sum_lusztigBasis_leftDeriv_left {r : ℕ} (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : Pi.single i 1 + ν = ν')
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : (Word r ν → ℂ) →ₗ[ℂ] (Word r ν' → ℂ) →ₗ[ℂ] A)
    (hM₁ : ∀ u ∈ lusztigRad r t ν, ∀ v, M u v = 0)
    (hM₂ : ∀ u, ∀ v ∈ lusztigRad r t ν', M u v = 0) :
    ∑ m : Fin (lusztigRank r t ν'),
      M ((qDiff t)⁻¹ • leftDerivMap r t i (lusztigBasis r t ν' m)) (lusztigDualBasis r t ν' m) =
      ∑ k : Fin (lusztigRank r t ν),
        M (lusztigBasis r t ν k)
          (wordMul hν (Pi.single (singletonWord i) 1) (lusztigDualBasis r t ν k)) := by
  have hexp : ∀ m : Fin (lusztigRank r t ν'),
      M ((qDiff t)⁻¹ • leftDerivMap r t i (lusztigBasis r t ν' m)) (lusztigDualBasis r t ν' m) =
        ∑ k : Fin (lusztigRank r t ν),
          lusztigForm r t ν'
            (lusztigBasis r t ν' m)
            (wordMul hν (Pi.single (singletonWord i) 1) (lusztigDualBasis r t ν k)) •
            M (lusztigBasis r t ν k) (lusztigDualBasis r t ν' m) := by
    intro m
    have h1 := map_eq_sum_lusztigBasis (M.flip (lusztigDualBasis r t ν' m))
      (fun u hu ↦ hM₁ u hu _) ((qDiff t)⁻¹ • leftDerivMap r t i (lusztigBasis r t ν' m))
    simp only [LinearMap.flip_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(lusztigForm_isSymm r t ν).eq, map_smul, smul_eq_mul,
      ← lusztigForm_wordMul_singleton_left t i hν, (lusztigForm_isSymm r t ν').eq]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 := map_eq_sum_lusztigDualBasis (M (lusztigBasis r t ν k)) (hM₂ _)
    (wordMul hν (Pi.single (singletonWord i) 1) (lusztigDualBasis r t ν k))
  exact h2.symm

/-- Dual-basis identity for `rightDerivMap` in the first factor (used for $F_i$ intertwining). -/
theorem sum_lusztigBasis_rightDeriv_left {r : ℕ} (t : ℝ) (i : Fin r)
    {ν ν' : Fin r → ℕ} (hν : ν + Pi.single i 1 = ν')
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : (Word r ν → ℂ) →ₗ[ℂ] (Word r ν' → ℂ) →ₗ[ℂ] A)
    (hM₁ : ∀ u ∈ lusztigRad r t ν, ∀ v, M u v = 0)
    (hM₂ : ∀ u, ∀ v ∈ lusztigRad r t ν', M u v = 0) :
    ∑ m : Fin (lusztigRank r t ν'),
      M ((qDiff t)⁻¹ • rightDerivMap r t i (lusztigBasis r t ν' m)) (lusztigDualBasis r t ν' m) =
      ∑ k : Fin (lusztigRank r t ν),
        M (lusztigBasis r t ν k)
          (wordMul hν (lusztigDualBasis r t ν k) (Pi.single (singletonWord i) 1)) := by
  have hexp : ∀ m : Fin (lusztigRank r t ν'),
      M ((qDiff t)⁻¹ • rightDerivMap r t i (lusztigBasis r t ν' m)) (lusztigDualBasis r t ν' m) =
        ∑ k : Fin (lusztigRank r t ν),
          lusztigForm r t ν'
            (lusztigBasis r t ν' m)
            (wordMul hν (lusztigDualBasis r t ν k) (Pi.single (singletonWord i) 1)) •
            M (lusztigBasis r t ν k) (lusztigDualBasis r t ν' m) := by
    intro m
    have h1 := map_eq_sum_lusztigBasis (M.flip (lusztigDualBasis r t ν' m))
      (fun u hu ↦ hM₁ u hu _) ((qDiff t)⁻¹ • rightDerivMap r t i (lusztigBasis r t ν' m))
    simp only [LinearMap.flip_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(lusztigForm_isSymm r t ν).eq, map_smul, smul_eq_mul,
      ← lusztigForm_wordMul_singleton_right t i hν, (lusztigForm_isSymm r t ν').eq]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 := map_eq_sum_lusztigDualBasis (M (lusztigBasis r t ν k)) (hM₂ _)
    (wordMul hν (lusztigDualBasis r t ν k) (Pi.single (singletonWord i) 1))
  exact h2.symm

/-- Dual-basis identity for `rCoprod` in the first factor (Hexagon 1: `(Δ ⊗ id) Θ`). -/
theorem sum_lusztigBasis_rCoprod_left {r : ℕ} (t : ℝ) {ν₁ ν₂ ν : Fin r → ℕ} (hν : ν₁ + ν₂ = ν)
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : (Word r ν₁ → ℂ) →ₗ[ℂ] (Word r ν₂ → ℂ) →ₗ[ℂ] (Word r ν → ℂ) →ₗ[ℂ] A)
    (hM₁ : ∀ u ∈ lusztigRad r t ν₁, ∀ v w, M u v w = 0)
    (hM₂ : ∀ u, ∀ v ∈ lusztigRad r t ν₂, ∀ w, M u v w = 0)
    (hM₃ : ∀ u v, ∀ w ∈ lusztigRad r t ν, M u v w = 0) :
    ∑ m : Fin (lusztigRank r t ν),
      ∑ w : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
        (lusztigBasis r t ν m w * rCoprod r t w.1 (x.1, y.1)) •
          M (Pi.single x 1) (Pi.single y 1) (lusztigDualBasis r t ν m) =
      ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
        M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l)
          (wordMul hν (lusztigDualBasis r t ν₁ k) (lusztigDualBasis r t ν₂ l)) := by
  have hexp : ∀ (m : Fin (lusztigRank r t ν)) (x : Word r ν₁) (y : Word r ν₂),
      M (Pi.single x 1) (Pi.single y 1) (lusztigDualBasis r t ν m) =
        ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
          (lusztigForm r t ν₁ (lusztigDualBasis r t ν₁ k) (Pi.single x 1) *
            lusztigForm r t ν₂ (lusztigDualBasis r t ν₂ l) (Pi.single y 1)) •
            M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l) (lusztigDualBasis r t ν m) := by
    intro m x y
    let φ₁ : (Word r ν₁ → ℂ) →ₗ[ℂ] A :=
      (M.flip (Pi.single y 1)).flip (lusztigDualBasis r t ν m)
    have h1 := map_eq_sum_lusztigBasis φ₁
      (fun u hu ↦ hM₁ u hu (Pi.single y 1) (lusztigDualBasis r t ν m)) (Pi.single x 1)
    simp only [φ₁, LinearMap.flip_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let φ₂ : (Word r ν₂ → ℂ) →ₗ[ℂ] A :=
      (M (lusztigBasis r t ν₁ k)).flip (lusztigDualBasis r t ν m)
    have h2 := map_eq_sum_lusztigBasis φ₂
      (fun v hv ↦ hM₂ _ v hv (lusztigDualBasis r t ν m)) (Pi.single y 1)
    simp only [φ₂, LinearMap.flip_apply] at h2
    rw [h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul, (lusztigForm_isSymm r t ν₁).eq (Pi.single x 1),
      (lusztigForm_isSymm r t ν₂).eq (Pi.single y 1)]
  have hinner : ∀ m : Fin (lusztigRank r t ν),
      (∑ w : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
        (lusztigBasis r t ν m w * rCoprod r t w.1 (x.1, y.1)) •
          M (Pi.single x 1) (Pi.single y 1) (lusztigDualBasis r t ν m)) =
      ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
        lusztigForm r t ν (lusztigBasis r t ν m)
          (wordMul hν (lusztigDualBasis r t ν₁ k) (lusztigDualBasis r t ν₂ l)) •
          M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l) (lusztigDualBasis r t ν m) := by
    intro m
    simp_rw [hexp, Finset.smul_sum, smul_smul]
    have hswapw : ∀ w : Word r ν,
        (∑ x : Word r ν₁, ∑ y : Word r ν₂,
          ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
            (lusztigBasis r t ν m w * rCoprod r t w.1 (x.1, y.1) *
              (lusztigForm r t ν₁ (lusztigDualBasis r t ν₁ k) (Pi.single x 1) *
                lusztigForm r t ν₂ (lusztigDualBasis r t ν₂ l) (Pi.single y 1))) •
              M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l) (lusztigDualBasis r t ν m)) =
        ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
          ∑ x : Word r ν₁, ∑ y : Word r ν₂,
            (lusztigBasis r t ν m w * rCoprod r t w.1 (x.1, y.1) *
              lusztigForm r t ν₁ (lusztigDualBasis r t ν₁ k) (Pi.single x 1) *
              lusztigForm r t ν₂ (lusztigDualBasis r t ν₂ l) (Pi.single y 1)) •
              M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l) (lusztigDualBasis r t ν m) := by
      intro w
      rw [sum_sum_swap4]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by congr 1; ring
    simp_rw [hswapw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [(lusztigForm_isSymm r t ν).eq, lusztigForm_wordMul t hν, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_smul.symm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact (map_eq_sum_lusztigDualBasis
    (M (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l)) (hM₃ _ _)
    (wordMul hν (lusztigDualBasis r t ν₁ k) (lusztigDualBasis r t ν₂ l))).symm

/-- Dual-basis identity for `rCoprod` in the second factor (Hexagon 2: `(id ⊗ Δ) Θ`). -/
theorem sum_lusztigBasis_rCoprod_right {r : ℕ} (t : ℝ) {ν₁ ν₂ ν : Fin r → ℕ} (hν : ν₁ + ν₂ = ν)
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (M : (Word r ν → ℂ) →ₗ[ℂ] (Word r ν₁ → ℂ) →ₗ[ℂ] (Word r ν₂ → ℂ) →ₗ[ℂ] A)
    (hM₁ : ∀ w ∈ lusztigRad r t ν, ∀ u v, M w u v = 0)
    (hM₂ : ∀ w, ∀ u ∈ lusztigRad r t ν₁, ∀ v, M w u v = 0)
    (hM₃ : ∀ w u, ∀ v ∈ lusztigRad r t ν₂, M w u v = 0) :
    ∑ m : Fin (lusztigRank r t ν),
      ∑ w : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
        (lusztigDualBasis r t ν m w * rCoprod r t w.1 (x.1, y.1)) •
          M (lusztigBasis r t ν m) (Pi.single x 1) (Pi.single y 1) =
      ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
        M (wordMul hν (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l))
          (lusztigDualBasis r t ν₁ k) (lusztigDualBasis r t ν₂ l) := by
  have hexp : ∀ (m : Fin (lusztigRank r t ν)) (x : Word r ν₁) (y : Word r ν₂),
      M (lusztigBasis r t ν m) (Pi.single x 1) (Pi.single y 1) =
        ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
          (lusztigForm r t ν₁ (lusztigBasis r t ν₁ k) (Pi.single x 1) *
            lusztigForm r t ν₂ (lusztigBasis r t ν₂ l) (Pi.single y 1)) •
            M (lusztigBasis r t ν m) (lusztigDualBasis r t ν₁ k) (lusztigDualBasis r t ν₂ l) := by
    intro m x y
    let φ₁ : (Word r ν₁ → ℂ) →ₗ[ℂ] A :=
      (M (lusztigBasis r t ν m)).flip (Pi.single y 1)
    have h1 := map_eq_sum_lusztigDualBasis φ₁
      (fun u hu ↦ hM₂ _ u hu (Pi.single y 1)) (Pi.single x 1)
    simp only [φ₁, LinearMap.flip_apply] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_eq_sum_lusztigDualBasis (M (lusztigBasis r t ν m) (lusztigDualBasis r t ν₁ k))
      (hM₃ _ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]
  have hinner : ∀ m : Fin (lusztigRank r t ν),
      (∑ w : Word r ν, ∑ x : Word r ν₁, ∑ y : Word r ν₂,
        (lusztigDualBasis r t ν m w * rCoprod r t w.1 (x.1, y.1)) •
          M (lusztigBasis r t ν m) (Pi.single x 1) (Pi.single y 1)) =
      ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
        lusztigForm r t ν
          (wordMul hν (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l))
          (lusztigDualBasis r t ν m) •
          M (lusztigBasis r t ν m) (lusztigDualBasis r t ν₁ k) (lusztigDualBasis r t ν₂ l) := by
    intro m
    simp_rw [hexp, Finset.smul_sum, smul_smul]
    have hswapw : ∀ w : Word r ν,
        (∑ x : Word r ν₁, ∑ y : Word r ν₂,
          ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
            (lusztigDualBasis r t ν m w * rCoprod r t w.1 (x.1, y.1) *
              (lusztigForm r t ν₁ (lusztigBasis r t ν₁ k) (Pi.single x 1) *
                lusztigForm r t ν₂ (lusztigBasis r t ν₂ l) (Pi.single y 1))) •
              M (lusztigBasis r t ν m) (lusztigDualBasis r t ν₁ k) (lusztigDualBasis r t ν₂ l)) =
        ∑ k : Fin (lusztigRank r t ν₁), ∑ l : Fin (lusztigRank r t ν₂),
          ∑ x : Word r ν₁, ∑ y : Word r ν₂,
            (lusztigDualBasis r t ν m w * rCoprod r t w.1 (x.1, y.1) *
              lusztigForm r t ν₁ (lusztigBasis r t ν₁ k) (Pi.single x 1) *
              lusztigForm r t ν₂ (lusztigBasis r t ν₂ l) (Pi.single y 1)) •
              M (lusztigBasis r t ν m) (lusztigDualBasis r t ν₁ k) (lusztigDualBasis r t ν₂ l) := by
      intro w
      rw [sum_sum_swap4]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by congr 1; ring
    simp_rw [hswapw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [lusztigForm_wordMul t hν, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_smul.symm
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let φ : (Word r ν → ℂ) →ₗ[ℂ] A :=
    (M.flip (lusztigDualBasis r t ν₁ k)).flip (lusztigDualBasis r t ν₂ l)
  have h2 := map_eq_sum_lusztigBasis φ
    (fun w hw ↦ hM₁ w hw _ _)
    (wordMul hν (lusztigBasis r t ν₁ k) (lusztigBasis r t ν₂ l))
  simpa only [φ, LinearMap.flip_apply] using h2.symm

end CategoryTheory
