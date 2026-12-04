module

public import PaperLib.NumberTheory.CayleyHamiltonPseudorepGMA.CayleyHamiltonQuotient
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Products and Powers of Determinant Laws and Noncommutative CRT

This module develops finite products and powers of determinant laws, matrix representation laws,
noncommutative Chinese remainder reconstruction for weighted and multiplicity-free families of
surjective matrix representations over an arbitrary field `k`, kernel identification
`D.kerIdeal = ⨅ i, ker (ρ i)`, and Brauer–Nesbitt / Chenevier uniqueness of blocks, dimensions,
multiplicities, kernels, and intertwining `k`-linear isomorphisms (Chenevier 2014, §2;
Bellaïche–Chenevier 2009, Proposition 1.3.1), proved under standard Lean axioms.

## Main Definitions

* `PolynomialLaw.DeterminantLaw.castDegree`, `pow`, and `finProd`: degree casts,
  pointwise powers, and finite products of determinant laws.
* `PolynomialLaw.DeterminantLaw.quotientKerIdealEquivPiMatrixPow` and
  `quotientKerIdealEquivPiMatrix`: canonical `k`-algebra isomorphism
  `(R ⧸ D.kerIdeal) ≃ₐ[k] ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k`.

## Main Results

* `PolynomialLaw.DeterminantLaw.charpoly_ofMatrixRep` and `charpolyRev_ofMatrixRep`:
  characteristic and reverse characteristic polynomials of `ofMatrixRep`.
* `PolynomialLaw.DeterminantLaw.ext_ground_of_infinite`: over an infinite integral domain,
  a determinant law is uniquely determined by its ground map.
* `PolynomialLaw.DeterminantLaw.isCoatom_ker_of_surjective_isSimpleRing`,
  `surjective_piAlgHom_of_pairwise_comaximal`, and `surjective_piAlgHom_matrixRep`:
  noncommutative Chinese remainder surjectivity.
* `PolynomialLaw.DeterminantLaw.kerIdeal_finProd_pow_ofMatrixRep` and
  `kerIdeal_finProd_ofMatrixRep`: kernel identification `D.kerIdeal = ⨅ i, ker (ρ i)` over any
  field `k`.
* `PolynomialLaw.DeterminantLaw.exists_linearEquiv_intertwining_matrixRep_of_ker_eq`,
  `uniqueness_finProd_pow_ofMatrixRep`, and `uniqueness_finProd_ofMatrixRep`: Brauer–Nesbitt /
  Chenevier uniqueness of blocks, dimensions, multiplicities, kernels, and simple modules up to
  permutation over any field `k`.
-/

open scoped TensorProduct Polynomial Matrix
open Polynomial TensorProduct

namespace PolynomialLaw.DeterminantLaw

public noncomputable section

universe u v w

/-! ### Part 1: Degree Casts, Powers, Finite Products, and Matrix Representation Laws -/

section ProductOps

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

/-- Reindex the degree of a determinant law along an equality `d₁ = d₂`. -/
def castDegree {d₁ d₂ : ℕ} (h : d₁ = d₂) (D : DeterminantLaw A R d₁) :
    DeterminantLaw A R d₂ where
  toPolynomialLaw := D.toPolynomialLaw
  isHomogeneous := h ▸ D.isHomogeneous
  isMultiplicative := D.isMultiplicative

@[simp] theorem toPolynomialLaw_castDegree {d₁ d₂ : ℕ} (h : d₁ = d₂) (D : DeterminantLaw A R d₁) :
    (D.castDegree h).toPolynomialLaw = D.toPolynomialLaw := by rfl

@[simp] theorem eval_castDegree {d₁ d₂ : ℕ} (h : d₁ = d₂) (D : DeterminantLaw A R d₁)
    (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    (D.castDegree h).eval S x = D.eval S x := by
  rw [eval_def, eval_def, toPolynomialLaw_castDegree]

@[simp] theorem ground_castDegree {d₁ d₂ : ℕ} (h : d₁ = d₂) (D : DeterminantLaw A R d₁) (r : R) :
    (D.castDegree h).ground r = D.ground r := by
  rw [ground_def, ground_def, toPolynomialLaw_castDegree]

@[simp] theorem charpoly_castDegree {d₁ d₂ : ℕ} (h : d₁ = d₂) (D : DeterminantLaw A R d₁) (r : R) :
    (D.castDegree h).charpoly r = D.charpoly r := by
  rw [charpoly_def, charpoly_def, eval_castDegree]

@[simp] theorem charpolyRev_castDegree {d₁ d₂ : ℕ} (h : d₁ = d₂) (D : DeterminantLaw A R d₁)
    (r : R) : (D.castDegree h).charpolyRev r = D.charpolyRev r := by
  rw [charpolyRev_def, charpolyRev_def, eval_castDegree]

@[simp] theorem trace_castDegree {d₁ d₂ : ℕ} (h : d₁ = d₂) (D : DeterminantLaw A R d₁) (r : R) :
    (D.castDegree h).trace r = D.trace r := by
  rw [trace_eq_neg_coeff_charpolyRev_one, trace_eq_neg_coeff_charpolyRev_one,
    charpolyRev_castDegree]

@[simp] theorem kerIdeal_castDegree {d₁ d₂ : ℕ} (h : d₁ = d₂) (D : DeterminantLaw A R d₁) :
    (D.castDegree h).kerIdeal = D.kerIdeal := by ext r; simp [mem_kerIdeal_iff]

@[simp] theorem compAlgHom_castDegree {R' : Type*} [Ring R'] [Algebra A R'] {d₁ d₂ : ℕ}
    (h : d₁ = d₂) (D : DeterminantLaw A R' d₁) (f : R →ₐ[A] R') :
    (D.castDegree h).compAlgHom f = (D.compAlgHom f).castDegree h :=
  ext_eval fun _ _ _ _ ↦ by simp

@[simp] theorem ground_oneLaw (r : R) : (one A R).ground r = 1 := by
  have h := eval_one_tmul (one A R) A r
  rw [eval_oneLaw, Algebra.algebraMap_self, RingHom.id_apply] at h; exact h.symm

/-- The `m`-th pointwise power of a degree-`d` determinant law, of degree `m * d`. -/
def pow (D : DeterminantLaw A R d) : (m : ℕ) → DeterminantLaw A R (m * d)
  | 0 => (one A R).castDegree (by simp)
  | m + 1 => ((D.pow m).mul D).castDegree (by ring)

@[simp] theorem eval_powLaw (D : DeterminantLaw A R d) (m : ℕ) (S : Type w) [CommRing S]
    [Algebra A S] (x : S ⊗[A] R) : (D.pow m).eval S x = (D.eval S x) ^ m := by
  induction m with
  | zero => simp [pow]
  | succ m ih => simp [pow, ih, pow_succ]

@[simp] theorem ground_powLaw (D : DeterminantLaw A R d) (m : ℕ) (r : R) :
    (D.pow m).ground r = (D.ground r) ^ m := by
  induction m with
  | zero => rw [pow, ground_castDegree, ground_oneLaw, pow_zero]
  | succ m ih =>
    change (((D.pow m).mul D).castDegree _).ground r = _
    rw [ground_castDegree, ground_mulLaw, ih, pow_succ]

@[simp] theorem charpoly_powLaw (D : DeterminantLaw A R d) (m : ℕ) (r : R) :
    (D.pow m).charpoly r = (D.charpoly r) ^ m := by simp [charpoly_def]

@[simp] theorem charpolyRev_powLaw (D : DeterminantLaw A R d) (m : ℕ) (r : R) :
    (D.pow m).charpolyRev r = (D.charpolyRev r) ^ m := by simp [charpolyRev_def]

@[simp] theorem trace_powLaw (D : DeterminantLaw A R d) (m : ℕ) (r : R) :
    (D.pow m).trace r = (m : A) * D.trace r := by
  induction m with
  | zero =>
    rw [trace_eq_neg_coeff_charpolyRev_one, charpolyRev_powLaw, pow_zero, Polynomial.coeff_one]
    simp
  | succ m ih =>
    change (((D.pow m).mul D).castDegree _).trace r = _
    rw [trace_castDegree, trace_mulLaw, LinearMap.add_apply, ih]; push_cast; ring

@[simp] theorem compAlgHom_pow {R' : Type*} [Ring R'] [Algebra A R'] (D : DeterminantLaw A R' d)
    (m : ℕ) (f : R →ₐ[A] R') : (D.pow m).compAlgHom f = (D.compAlgHom f).pow m :=
  ext_eval fun _ _ _ _ ↦ by simp

/-- Finite product `∏ i : Fin r, D i` of determinant laws, of degree `∑ i : Fin r, d i`. -/
def finProd : {r : ℕ} → {d : Fin r → ℕ} → (∀ i : Fin r, DeterminantLaw A R (d i)) →
    DeterminantLaw A R (∑ i : Fin r, d i)
  | 0, _, _ => (one A R).castDegree (by simp)
  | r + 1, d, D =>
      ((finProd (fun i : Fin r ↦ D i.castSucc)).mul (D (Fin.last r))).castDegree
        (Fin.sum_univ_castSucc d).symm

@[simp] theorem eval_finProd {r : ℕ} {d : Fin r → ℕ} (D : ∀ i : Fin r, DeterminantLaw A R (d i))
    (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    (finProd D).eval S x = ∏ i : Fin r, (D i).eval S x := by
  induction r with
  | zero => simp [finProd]
  | succ r ih => simp [finProd, ih, Fin.prod_univ_castSucc]

@[simp] theorem ground_finProd {r : ℕ} {d : Fin r → ℕ} (D : ∀ i : Fin r, DeterminantLaw A R (d i))
    (a : R) : (finProd D).ground a = ∏ i : Fin r, (D i).ground a := by
  induction r with
  | zero =>
    rw [finProd, ground_castDegree, ground_oneLaw, Finset.univ_eq_empty, Finset.prod_empty]
  | succ r ih =>
    change (((finProd (fun i : Fin r ↦ D i.castSucc)).mul (D (Fin.last r))).castDegree _).ground a =
      _
    rw [ground_castDegree, ground_mulLaw, ih, Fin.prod_univ_castSucc]

@[simp] theorem charpoly_finProd {r : ℕ} {d : Fin r → ℕ}
    (D : ∀ i : Fin r, DeterminantLaw A R (d i)) (a : R) :
    (finProd D).charpoly a = ∏ i : Fin r, (D i).charpoly a := by simp [charpoly_def]

@[simp] theorem charpolyRev_finProd {r : ℕ} {d : Fin r → ℕ}
    (D : ∀ i : Fin r, DeterminantLaw A R (d i)) (a : R) :
    (finProd D).charpolyRev a = ∏ i : Fin r, (D i).charpolyRev a := by simp [charpolyRev_def]

@[simp] theorem trace_finProd {r : ℕ} {d : Fin r → ℕ} (D : ∀ i : Fin r, DeterminantLaw A R (d i))
    (a : R) : (finProd D).trace a = ∑ i : Fin r, (D i).trace a := by
  induction r with
  | zero =>
    rw [trace_eq_neg_coeff_charpolyRev_one, charpolyRev_finProd, Finset.univ_eq_empty,
      Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]; simp
  | succ r ih =>
    change (((finProd (fun i : Fin r ↦ D i.castSucc)).mul (D (Fin.last r))).castDegree _).trace a =
      _
    rw [trace_castDegree, trace_mulLaw, LinearMap.add_apply, ih, Fin.sum_univ_castSucc]

theorem compAlgHom_finProd {R' : Type*} [Ring R'] [Algebra A R'] {r : ℕ} {d : Fin r → ℕ}
    (D : ∀ i : Fin r, DeterminantLaw A R' (d i)) (f : R →ₐ[A] R') :
    (finProd D).compAlgHom f = finProd (fun i ↦ (D i).compAlgHom f) :=
  ext_eval fun _ _ _ _ ↦ by simp

@[simp] theorem charpoly_ofMatrixRep (ρ : R →ₐ[A] Matrix (Fin d) (Fin d) A) (r : R) :
    (ofMatrixRep ρ).charpoly r = (ρ r).charpoly := by
  have h : (ofMatrixRep ρ).charpoly r =
      ((ofMatrixDet A (Fin d)).compAlgHom ρ).charpoly r := by
    rw [charpoly_def, charpoly_def, eval_ofMatrixRep, eval_compAlgHom, eval_ofMatrixDet]
  rw [h, charpoly_compAlgHom, charpoly_ofMatrixDet]

@[simp] theorem charpolyRev_ofMatrixRep (ρ : R →ₐ[A] Matrix (Fin d) (Fin d) A) (r : R) :
    (ofMatrixRep ρ).charpolyRev r = (ofMatrixDet A (Fin d)).charpolyRev (ρ r) := by
  have h : (ofMatrixRep ρ).charpolyRev r =
      ((ofMatrixDet A (Fin d)).compAlgHom ρ).charpolyRev r := by
    rw [charpolyRev_def, charpolyRev_def, eval_ofMatrixRep, eval_compAlgHom, eval_ofMatrixDet]
  rw [h, charpolyRev_compAlgHom]

private lemma exists_mvPoly_lift_det {B : Type u} [CommRing B] {Q : Type v} [Ring Q] [Algebra B Q]
    {S : Type*} [CommRing S] [Algebra B S] (z : S ⊗[B] Q) :
    ∃ (n : ℕ) (t : Fin n → Q) (φ : MvPolynomial (Fin n) B →ₐ[B] S),
      φ.toLinearMap.rTensor Q (∑ i : Fin n, MvPolynomial.X i ⊗ₜ[B] t i) = z := by
  have hlist : ∃ L : List (S × Q), z = (L.map fun p ↦ p.1 ⊗ₜ[B] p.2).sum := by
    induction z using TensorProduct.inductionOn with
    | tmul s q => exact ⟨[(s, q)], by simp⟩
    | add _ _ h₁ h₂ =>
      rcases h₁ with ⟨L₁, rfl⟩; rcases h₂ with ⟨L₂, rfl⟩; exact ⟨L₁ ++ L₂, by simp⟩
  rcases hlist with ⟨L, rfl⟩
  refine ⟨L.length, fun i ↦ (L.get i).2, MvPolynomial.aeval fun i ↦ (L.get i).1, ?_⟩
  rw [map_sum, ← List.sum_ofFn]; congr 1
  rw [show List.ofFn (fun i : Fin L.length ↦
      ((MvPolynomial.aeval fun i : Fin L.length ↦ (L.get i).1).toLinearMap.rTensor Q)
        (MvPolynomial.X i ⊗ₜ[B] (L.get i).2)) =
      List.ofFn (fun i : Fin L.length ↦ (L.get i).1 ⊗ₜ[B] (L.get i).2) by
    congr 1; ext i; rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, MvPolynomial.aeval_X]]
  exact List.ext_getElem (by simp) (by simp)

/-- Over an infinite integral domain `k`, a determinant law is determined by its ground map. -/
theorem ext_ground_of_infinite {k : Type u} [CommRing k] [IsDomain k] [Infinite k]
    {Q : Type v} [Ring Q] [Algebra k Q] {D₁ D₂ : DeterminantLaw k Q d}
    (h : ∀ r : Q, D₁.ground r = D₂.ground r) : D₁ = D₂ := by
  apply ext_eval; intro S _ _ x
  rcases exists_mvPoly_lift_det x with ⟨n, t, φ, rfl⟩
  let x₀ : MvPolynomial (Fin n) k ⊗[k] Q := ∑ i : Fin n, MvPolynomial.X i ⊗ₜ[k] t i
  rw [← D₁.eval_isCompat φ x₀, ← D₂.eval_isCompat φ x₀]; congr 1
  apply MvPolynomial.funext; intro a
  let ev : MvPolynomial (Fin n) k →ₐ[k] k := MvPolynomial.aeval a
  change ev _ = ev _
  rw [D₁.eval_isCompat ev x₀, D₂.eval_isCompat ev x₀]
  have harg : ev.toLinearMap.rTensor Q x₀ = (1 : k) ⊗ₜ[k] (∑ i : Fin n, a i • t i) := by
    simp only [x₀, map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ev,
      MvPolynomial.aeval_X, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [harg, eval_one_tmul, eval_one_tmul, h]

end ProductOps

/-! ### Part 2: Noncommutative CRT, Kernel Identification, and Multiplicity-Free Uniqueness -/

section NoncommCRT

variable {k : Type u} [Field k] {R : Type v} [Ring R] [Algebra k R]

private lemma twoSidedIdeal_sup_mem_iff (I J : TwoSidedIdeal R) (x : R) :
    x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x := by
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk' {z : R | ∃ a ∈ I, ∃ b ∈ J, a + b = z}
    ⟨0, I.zero_mem, 0, J.zero_mem, zero_add 0⟩
    (fun ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ ↦
      ⟨a₁ + a₂, I.add_mem ha₁ ha₂, b₁ + b₂, J.add_mem hb₁ hb₂, by rw [← h₁, ← h₂]; abel⟩)
    (fun ⟨a, ha, b, hb, h⟩ ↦ ⟨-a, I.neg_mem ha, -b, J.neg_mem hb, by rw [← h]; abel⟩)
    (fun {r _} ⟨a, ha, b, hb, h⟩ ↦
      ⟨r * a, I.mul_mem_left r _ ha, r * b, J.mul_mem_left r _ hb, by rw [← h, mul_add]⟩)
    (fun {_ r} ⟨a, ha, b, hb, h⟩ ↦
      ⟨a * r, I.mul_mem_right _ r ha, b * r, J.mul_mem_right _ r hb, by rw [← h, add_mul]⟩)
  have hK : I ⊔ J = K := le_antisymm
    (sup_le (fun a ha ↦ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a).mpr ⟨a, ha, 0, J.zero_mem,
      add_zero a⟩)
      (fun b hb ↦ (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ b).mpr ⟨0, I.zero_mem, b, hb, zero_add b⟩))
    (fun z hz ↦ by
      rcases (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ z).mp hz with ⟨a, ha, b, hb, rfl⟩
      exact (I ⊔ J).add_mem ((le_sup_left : I ≤ I ⊔ J) ha) ((le_sup_right : J ≤ I ⊔ J) hb))
  rw [hK]; exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- The two-sided kernel of a surjective ring homomorphism onto a simple ring is a coatom. -/
theorem isCoatom_ker_of_surjective_isSimpleRing {S : Type*} [Ring S] [IsSimpleRing S]
    (f : R →+* S) (hf : Function.Surjective f) : IsCoatom (TwoSidedIdeal.ker f) := by
  refine ⟨fun htop ↦ ?_, fun I hI ↦ ?_⟩
  · have h1 : (1 : R) ∈ TwoSidedIdeal.ker f := htop.symm ▸ TwoSidedIdeal.mem_top R
    rw [TwoSidedIdeal.mem_ker, map_one] at h1; exact one_ne_zero h1
  · have hstrict : ∃ x ∈ I, x ∉ TwoSidedIdeal.ker f := by
      by_contra h; push Not at h; exact (not_le_of_gt hI) (fun x hx ↦ h x hx)
    rcases hstrict with ⟨x, hxI, hxker⟩; rw [TwoSidedIdeal.mem_ker] at hxker
    let J : TwoSidedIdeal S := TwoSidedIdeal.mk' (f '' (I : Set R)) ⟨0, I.zero_mem, map_zero f⟩
      (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem ha hb, map_add f a b⟩)
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, I.neg_mem ha, map_neg f a⟩)
      (by rintro s _ ⟨a, ha, rfl⟩; rcases hf s with ⟨r, rfl⟩
          exact ⟨r * a, I.mul_mem_left r a ha, map_mul f r a⟩)
      (by rintro _ s ⟨a, ha, rfl⟩; rcases hf s with ⟨r, rfl⟩
          exact ⟨a * r, I.mul_mem_right a r ha, map_mul f a r⟩)
    rcases (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ 1).mp
      (IsSimpleRing.one_mem_of_ne_zero_mem J hxker
        ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (f x)).mpr ⟨x, hxI, rfl⟩)) with ⟨y, hyI, hfy⟩
    have hsub : 1 - y ∈ TwoSidedIdeal.ker f := by
      rw [TwoSidedIdeal.mem_ker, map_sub, map_one, hfy, sub_self]
    have h1I : (1 : R) ∈ I := by simpa [sub_add_cancel] using I.add_mem (hI.le hsub) hyI
    exact eq_top_iff.mpr fun r _ ↦ by simpa using I.mul_mem_left r 1 h1I

private lemma one_sub_list_prod_mem {I : TwoSidedIdeal R} :
    ∀ L : List R, (∀ x ∈ L, 1 - x ∈ I) → 1 - L.prod ∈ I
  | [], _ => by simp
  | x :: xs, h => by
    rw [show 1 - (x :: xs).prod = (1 - x) + x * (1 - xs.prod) by
      rw [List.prod_cons, mul_sub, mul_one]; abel]
    exact I.add_mem (h x List.mem_cons_self)
      (I.mul_mem_left x _ (one_sub_list_prod_mem xs fun y hy ↦ h y (List.mem_cons_of_mem x hy)))

private lemma list_prod_mem_of_mem {I : TwoSidedIdeal R} :
    ∀ {L : List R} {x : R}, x ∈ L → x ∈ I → L.prod ∈ I
  | [], _, hx, _ => absurd hx List.not_mem_nil
  | _ :: _, _, hx, hxI => by
    rw [List.prod_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact I.mul_mem_right _ _ hxI
    · exact I.mul_mem_left _ _ (list_prod_mem_of_mem hmem hxI)

/-- Noncommutative Chinese remainder theorem: if `ρ_i : R →ₐ[k] S_i` are surjective with pairwise
comaximal two-sided kernels, then `AlgHom.pi ρ : R →ₐ[k] ∀ i, S i` is surjective. -/
theorem surjective_piAlgHom_of_pairwise_comaximal {r : ℕ} {S : Fin r → Type*}
    [∀ i, Ring (S i)] [∀ i, Algebra k (S i)] (ρ : ∀ i : Fin r, R →ₐ[k] S i)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hcomax : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ⊔ TwoSidedIdeal.ker (ρ j).toRingHom = ⊤) :
    Function.Surjective (AlgHom.pi ρ) := by
  classical
  have hex_idem : ∀ i : Fin r, ∃ e : R,
      1 - e ∈ TwoSidedIdeal.ker (ρ i).toRingHom ∧
      ∀ j : Fin r, j ≠ i → e ∈ TwoSidedIdeal.ker (ρ j).toRingHom := fun i ↦ by
    have hpair : ∀ j : Fin r, j ≠ i →
        ∃ b : R, 1 - b ∈ TwoSidedIdeal.ker (ρ i).toRingHom ∧
          b ∈ TwoSidedIdeal.ker (ρ j).toRingHom := fun j hji ↦ by
      have h1 : (1 : R) ∈ TwoSidedIdeal.ker (ρ i).toRingHom ⊔ TwoSidedIdeal.ker (ρ j).toRingHom :=
        (hcomax hji.symm).symm ▸ TwoSidedIdeal.mem_top R
      rcases (twoSidedIdeal_sup_mem_iff _ _ 1).mp h1 with ⟨a, ha, b, hb, hab⟩
      exact ⟨b, (eq_sub_of_add_eq hab) ▸ ha, hb⟩
    let b : Fin r → R := fun j ↦ if h : j ≠ i then Classical.choose (hpair j h) else 1
    refine ⟨(((Finset.univ.erase i).toList).map b).prod, one_sub_list_prod_mem _ fun x hx ↦ ?_,
      fun j hji ↦ list_prod_mem_of_mem
        (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
          rfl⟩) (by simpa [b, hji] using (Classical.choose_spec (hpair j hji)).2)⟩
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
    simpa [b, hji] using (Classical.choose_spec (hpair j hji)).1
  intro y
  let e : Fin r → R := fun i ↦ Classical.choose (hex_idem i)
  let pre : Fin r → R := fun i ↦ Classical.choose (hsurj i (y i))
  refine ⟨∑ i : Fin r, pre i * e i, ?_⟩
  ext j; simp only [AlgHom.pi_apply, map_sum, map_mul]
  rw [Finset.sum_eq_single j]
  · have h1e : 1 - e j ∈ TwoSidedIdeal.ker (ρ j).toRingHom := (Classical.choose_spec (hex_idem j)).1
    rw [TwoSidedIdeal.mem_ker] at h1e
    have hej : ρ j (e j) = 1 :=
      (sub_eq_zero.mp (by simpa [map_sub, map_one] using h1e : (1 : S j) - ρ j (e j) = 0)).symm
    rw [hej, mul_one]; exact Classical.choose_spec (hsurj j (y j))
  · intro i _ hij
    have heij := (Classical.choose_spec (hex_idem i)).2 j hij.symm
    rw [TwoSidedIdeal.mem_ker] at heij
    change ρ j (pre i) * (ρ j).toRingHom (e i) = 0; rw [heij, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Noncommutative CRT surjectivity for surjective matrix representations with positive dimensions
and pairwise distinct two-sided kernels. -/
theorem surjective_piAlgHom_matrixRep {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom) :
    Function.Surjective (AlgHom.pi ρ) := by
  refine surjective_piAlgHom_of_pairwise_comaximal ρ hsurj fun i j hij ↦ ?_
  have : Nonempty (Fin (d i)) := Fin.pos_iff_nonempty.mp (hd i)
  have : Nonempty (Fin (d j)) := Fin.pos_iff_nonempty.mp (hd j)
  have hci := isCoatom_ker_of_surjective_isSimpleRing (ρ i).toRingHom (hsurj i)
  have hcj := isCoatom_ker_of_surjective_isSimpleRing (ρ j).toRingHom (hsurj j)
  by_contra hne
  have hi : TwoSidedIdeal.ker (ρ i).toRingHom =
      TwoSidedIdeal.ker (ρ i).toRingHom ⊔ TwoSidedIdeal.ker (ρ j).toRingHom := by
    by_contra hlt; exact hne (hci.2 _ (lt_of_le_of_ne le_sup_left hlt))
  have hj : TwoSidedIdeal.ker (ρ j).toRingHom =
      TwoSidedIdeal.ker (ρ i).toRingHom ⊔ TwoSidedIdeal.ker (ρ j).toRingHom := by
    by_contra hlt; exact hne (hcj.2 _ (lt_of_le_of_ne le_sup_right hlt))
  exact hdist hij (hi.trans hj.symm)

private lemma natDegree_one_sub_C_mul_X {c : k} (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X).natDegree = 1 :=
  le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      split_ifs <;> first | omega | simp)
    (Polynomial.le_natDegree_of_ne_zero <| by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      simp [hc])

private lemma charpolyRev_ofMatrixDet_mul_single {n : ℕ} (M : Matrix (Fin n) (Fin n) k)
    (a b : Fin n) :
    (ofMatrixDet k (Fin n)).charpolyRev (M * Matrix.single b a (1 : k)) =
      1 - Polynomial.C (M a b) * Polynomial.X := by
  rw [charpolyRev_def, eval_ofMatrixDet]
  let B : Matrix (Fin n) (Fin n) (Polynomial k) :=
    (matrixEquivTensor (Fin n) k (Polynomial k)).symm
      ((1 : Polynomial k) ⊗ₜ[k] (1 : Matrix (Fin n) (Fin n) k) -
        Polynomial.X ⊗ₜ[k] (M * Matrix.single b a (1 : k)))
  have hB : ∀ p q : Fin n,
      B p q = (if p = q then (1 : Polynomial k) else 0) -
        (if q = a then Polynomial.C (M p b) * Polynomial.X else 0) := fun p q ↦ by
    simp only [B, map_sub, matrixEquivTensor_apply_symm, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul, one_mul]
    congr 1
    · split_ifs <;> simp
    · simp only [Matrix.mul_apply, Matrix.single_apply]
      by_cases hqa : q = a
      · subst hqa
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single b]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), mul_one, mul_comm]; rfl
        · intro c _ hcb
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hcb), mul_zero]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqa)]
        have h0 : ∑ c : Fin n, M p c * (if b = c ∧ a = q then (1 : k) else 0) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hqa), mul_zero]
        rw [h0, map_zero, mul_zero]
  change B.det = 1 - Polynomial.C (M a b) * Polynomial.X
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, Units.smul_def]
    rw [Finset.prod_eq_single a]
    · simp [hB]
    · intro q _ hqa; simp [hB, hqa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro σ _ hσ
    have hex : ∃ q : Fin n, q ≠ a ∧ σ q ≠ q := by
      by_contra hall; push Not at hall; apply hσ; refine Equiv.Perm.ext fun q ↦ ?_
      by_cases hqa : q = a
      · subst hqa; by_contra hne; exact hne (σ.injective (hall (σ q) hne))
      · exact hall q hqa
    rcases hex with ⟨q, hqa, hσq⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hB, hqa, hσq]), smul_zero]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

/-- Kernel identification for a weighted product of surjective matrix representations with positive
dimensions, positive multiplicities, and pairwise distinct kernels. -/
theorem kerIdeal_finProd_pow_ofMatrixRep {r : ℕ} {d m : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (hm : ∀ i, 0 < m i) (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom) :
    (finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow (m i))).kerIdeal =
      ⨅ i : Fin r, TwoSidedIdeal.ker (ρ i).toRingHom := by
  let D := finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow (m i))
  apply le_antisymm
  · intro x hx
    rw [TwoSidedIdeal.mem_iInf]; intro i₀; rw [TwoSidedIdeal.mem_ker]; by_contra hne
    have hex : ∃ a b : Fin (d i₀), ρ i₀ x a b ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Matrix.ext fun a b ↦ hall a b)
    rcases hex with ⟨a, b, hab⟩
    let target : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k :=
      fun i ↦ if h : i = i₀ then h ▸ Matrix.single b a (1 : k) else 0
    rcases surjective_piAlgHom_matrixRep hd ρ hsurj hdist target with ⟨u, hu⟩
    have hchar1 : D.charpolyRev (x * u) = 1 := by
      rw [charpolyRev_def, show (1 : Polynomial k) ⊗ₜ[k] (1 : R) - Polynomial.X ⊗ₜ[k] (x * u) =
        (1 : Polynomial k) ⊗ₜ[k] (1 : R) + (-Polynomial.X) ⊗ₜ[k] (x * u) by
        rw [TensorProduct.neg_tmul, sub_eq_add_neg],
        D.eval_add_tmul_of_mem_kerIdeal (D.kerIdeal.mul_mem_right x u hx) (Polynomial k)]
      exact eval_one D (Polynomial k)
    have hchar_prod : D.charpolyRev (x * u) =
        (1 - Polynomial.C (ρ i₀ x a b) * Polynomial.X) ^ (m i₀) := by
      simp only [D, charpolyRev_finProd, charpolyRev_powLaw]
      rw [Finset.prod_eq_single i₀]
      · have hui : ρ i₀ u = Matrix.single b a (1 : k) := by simpa [target] using congrFun hu i₀
        rw [charpolyRev_ofMatrixRep, map_mul, hui, charpolyRev_ofMatrixDet_mul_single]
      · intro j _ hji
        have huj : ρ j u = 0 := by simpa [target, hji] using congrFun hu j
        have h0 : (ofMatrixDet k (Fin (d j))).charpolyRev 0 = 1 := by
          rw [charpolyRev_def, TensorProduct.tmul_zero, sub_zero]
          exact eval_one (ofMatrixDet k (Fin (d j))) (Polynomial k)
        rw [charpolyRev_ofMatrixRep, map_mul, huj, mul_zero, h0, one_pow]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    rw [hchar1] at hchar_prod
    have h0 := congrArg Polynomial.natDegree hchar_prod
    rw [Polynomial.natDegree_one, Polynomial.natDegree_pow, natDegree_one_sub_C_mul_X hab,
      mul_one] at h0
    exact (Nat.ne_of_gt (hm i₀)) h0.symm
  · intro x hx
    rw [TwoSidedIdeal.mem_iInf] at hx; rw [mem_kerIdeal_iff]; intro S _ _ y
    simp only [eval_finProd, eval_powLaw, eval_ofMatrixRep]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hxi : ρ i x = 0 := (TwoSidedIdeal.mem_ker (f := (ρ i).toRingHom)).mp (hx i)
    rw [map_add, LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, hxi,
      TensorProduct.tmul_zero, add_zero]

/-- Kernel identification for a multiplicity-free product of surjective matrix representations
over an arbitrary field `k`. -/
theorem kerIdeal_finProd_ofMatrixRep {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom) :
    (finProd (fun i : Fin r ↦ ofMatrixRep (ρ i))).kerIdeal =
      ⨅ i : Fin r, TwoSidedIdeal.ker (ρ i).toRingHom := by
  have heq : finProd (fun i : Fin r ↦ ofMatrixRep (ρ i)) =
      (finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow 1)).castDegree (by simp) :=
    ext_eval fun _ _ _ _ ↦ by simp
  rw [heq, kerIdeal_castDegree]
  exact kerIdeal_finProd_pow_ofMatrixRep hd (fun _ ↦ Nat.one_pos) ρ hsurj hdist

private def quotientEquivPiMatrixOfKer {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom)
    (I : TwoSidedIdeal R) (hI : I = ⨅ i : Fin r, TwoSidedIdeal.ker (ρ i).toRingHom) :
    (R ⧸ I) ≃ₐ[k] ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k := by
  let Φ := AlgHom.pi ρ
  have hvan : ∀ x ∈ I, Φ x = 0 := fun x hx ↦ by
    rw [hI, TwoSidedIdeal.mem_iInf] at hx
    ext i a b
    have hxi : ρ i x = 0 := (TwoSidedIdeal.mem_ker (f := (ρ i).toRingHom)).mp (hx i)
    change ρ i x a b = 0; simp [hxi]
  refine AlgEquiv.ofBijective (quotientLiftₐ I Φ hvan) ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · rcases quotientMkₐ_surjective (A := k) I x with ⟨a, rfl⟩
    rcases quotientMkₐ_surjective (A := k) I y with ⟨b, rfl⟩
    rw [quotientLiftₐ_mk, quotientLiftₐ_mk] at hxy
    have hsub : a - b ∈ I := by
      rw [hI, TwoSidedIdeal.mem_iInf]; intro i
      rw [TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero]
      exact congrFun hxy i
    have hq := (quotientMkₐ_eq_zero_iff (A := k) I).mpr hsub
    rwa [map_sub, sub_eq_zero] at hq
  · rcases surjective_piAlgHom_matrixRep hd ρ hsurj hdist y with ⟨a, ha⟩
    exact ⟨quotientMkₐ k I a, by rw [quotientLiftₐ_mk]; exact ha⟩

private lemma quotientEquivPiMatrixOfKer_mk {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom)
    (I : TwoSidedIdeal R) (hI : I = ⨅ i : Fin r, TwoSidedIdeal.ker (ρ i).toRingHom)
    (a : R) (i : Fin r) :
    quotientEquivPiMatrixOfKer hd ρ hsurj hdist I hI (quotientMkₐ k I a) i = ρ i a :=
  congrFun (quotientLiftₐ_mk I (AlgHom.pi ρ) _ a) i

/-- Canonical `k`-algebra isomorphism `(R ⧸ D.kerIdeal) ≃ₐ[k] ∀ i, M_{d_i}(k)` for a weighted
product of surjective matrix representations. -/
def quotientKerIdealEquivPiMatrixPow {r : ℕ} {d m : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (hm : ∀ i, 0 < m i) (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom) :
    (R ⧸ (finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow (m i))).kerIdeal) ≃ₐ[k]
      ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k :=
  quotientEquivPiMatrixOfKer hd ρ hsurj hdist _
    (kerIdeal_finProd_pow_ofMatrixRep hd hm ρ hsurj hdist)

@[simp] theorem quotientKerIdealEquivPiMatrixPow_mk {r : ℕ} {d m : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (hm : ∀ i, 0 < m i) (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom)
    (a : R) (i : Fin r) :
    quotientKerIdealEquivPiMatrixPow hd hm ρ hsurj hdist (quotientMkₐ k _ a) i = ρ i a :=
  quotientEquivPiMatrixOfKer_mk hd ρ hsurj hdist _ _ a i

/-- Canonical `k`-algebra isomorphism `(R ⧸ D.kerIdeal) ≃ₐ[k] ∀ i, M_{d_i}(k)` for a
multiplicity-free product of surjective matrix representations. -/
def quotientKerIdealEquivPiMatrix {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom) :
    (R ⧸ (finProd (fun i : Fin r ↦ ofMatrixRep (ρ i))).kerIdeal) ≃ₐ[k]
      ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k :=
  quotientEquivPiMatrixOfKer hd ρ hsurj hdist _
    (kerIdeal_finProd_ofMatrixRep hd ρ hsurj hdist)

@[simp] theorem quotientKerIdealEquivPiMatrix_mk {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (hsurj : ∀ i, Function.Surjective (ρ i))
    (hdist : Pairwise fun i j ↦
      TwoSidedIdeal.ker (ρ i).toRingHom ≠ TwoSidedIdeal.ker (ρ j).toRingHom)
    (a : R) (i : Fin r) :
    quotientKerIdealEquivPiMatrix hd ρ hsurj hdist (quotientMkₐ k _ a) i = ρ i a :=
  quotientEquivPiMatrixOfKer_mk hd ρ hsurj hdist _ _ a i

private lemma isCoatom_piMatrix_iff {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i)
    (M : TwoSidedIdeal (∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k)) :
    IsCoatom M ↔ ∃ i : Fin r,
      M = TwoSidedIdeal.ker (Pi.evalRingHom (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) k) i) := by
  classical
  constructor
  · intro hM
    have h1 : (1 : ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) k) ∉ M := fun h1M ↦
      hM.1 (eq_top_iff.mpr fun x _ ↦ by simpa using M.mul_mem_left x 1 h1M)
    have hex : ∃ i : Fin r, Pi.single (M := fun j ↦ Matrix (Fin (d j)) (Fin (d j)) k) i 1 ∉ M := by
      by_contra hall; push Not at hall
      have hsum : (∑ i : Fin r,
          Pi.single (M := fun j ↦ Matrix (Fin (d j)) (Fin (d j)) k) i 1) = 1 := by
        ext j a b; rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro c _ hcj; simp [Pi.single_eq_of_ne (Ne.symm hcj)]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hmem : (∑ i : Fin r,
          Pi.single (M := fun j ↦ Matrix (Fin (d j)) (Fin (d j)) k) i 1) ∈ M := by
        clear hsum h1
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha]; exact M.add_mem (hall a) ih
      exact h1 (hsum ▸ hmem)
    rcases hex with ⟨i, hei⟩
    have : Nonempty (Fin (d i)) := Fin.pos_iff_nonempty.mp (hd i)
    let πi := Pi.evalRingHom (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) k) i
    have hle : M ≤ TwoSidedIdeal.ker πi := fun x hx ↦ by
      rw [TwoSidedIdeal.mem_ker]; by_contra hxi
      let J : TwoSidedIdeal (Matrix (Fin (d i)) (Fin (d i)) k) := TwoSidedIdeal.mk' (πi '' M)
        ⟨0, M.zero_mem, map_zero πi⟩
        (by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, M.add_mem ha hb, map_add πi a b⟩)
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, M.neg_mem ha, map_neg πi a⟩)
        (by rintro A _ ⟨a, ha, rfl⟩; exact ⟨Pi.single i A * a, M.mul_mem_left _ _ ha, by simp [πi]⟩)
        (by rintro _ A ⟨a, ha, rfl⟩; exact ⟨a * Pi.single i A, M.mul_mem_right _ _ ha,
          by simp [πi]⟩)
      rcases (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ 1).mp
        (IsSimpleRing.one_mem_of_ne_zero_mem J hxi
          ((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ (πi x)).mpr ⟨x, hx, rfl⟩)) with ⟨y, hyM, hyi⟩
      have he_eq : Pi.single (M := fun j ↦ Matrix (Fin (d j)) (Fin (d j)) k) i 1 =
          Pi.single (M := fun j ↦ Matrix (Fin (d j)) (Fin (d j)) k) i 1 * y := by
        ext j a b; by_cases hji : j = i
        · subst hji; simp only [Pi.mul_apply, Pi.single_eq_same, one_mul]
          exact congrFun (congrFun hyi.symm a) b
        · simp [Pi.single_eq_of_ne hji]
      exact hei (he_eq ▸ M.mul_mem_left _ _ hyM)
    have htop : TwoSidedIdeal.ker πi ≠ ⊤ := fun ht ↦ by
      have h1k : (1 : ∀ j : Fin r, Matrix (Fin (d j)) (Fin (d j)) k) ∈ TwoSidedIdeal.ker πi :=
        ht.symm ▸ TwoSidedIdeal.mem_top _
      rw [TwoSidedIdeal.mem_ker, map_one] at h1k; exact one_ne_zero h1k
    refine ⟨i, ?_⟩; by_contra hne; exact htop (hM.2 _ (lt_of_le_of_ne hle hne))
  · rintro ⟨i, rfl⟩
    have : Nonempty (Fin (d i)) := Fin.pos_iff_nonempty.mp (hd i)
    exact isCoatom_ker_of_surjective_isSimpleRing
      (Pi.evalRingHom (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) k) i) (Function.surjective_eval i)

private def quotientEquivMatrixOfSurj {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (hρ : Function.Surjective ρ) :
    (R ⧸ TwoSidedIdeal.ker ρ.toRingHom) ≃ₐ[k] Matrix (Fin n) (Fin n) k := by
  let I := TwoSidedIdeal.ker ρ.toRingHom
  refine AlgEquiv.ofBijective
    (quotientLiftₐ I ρ (fun _ hx ↦ (TwoSidedIdeal.mem_ker (f := ρ.toRingHom)).mp hx))
    ⟨fun x y hxy ↦ ?_, fun M ↦ ?_⟩
  · rcases quotientMkₐ_surjective (A := k) I x with ⟨a, rfl⟩
    rcases quotientMkₐ_surjective (A := k) I y with ⟨b, rfl⟩
    rw [quotientLiftₐ_mk, quotientLiftₐ_mk] at hxy
    have hsub : a - b ∈ I := by
      rw [TwoSidedIdeal.mem_ker, map_sub]; exact sub_eq_zero.mpr hxy
    have hq := (quotientMkₐ_eq_zero_iff (A := k) I).mpr hsub
    rwa [map_sub, sub_eq_zero] at hq
  · rcases hρ M with ⟨a, rfl⟩; exact ⟨quotientMkₐ k I a, quotientLiftₐ_mk _ _ _ a⟩

private def matrixEquivOfKerEq {n m : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (σ : R →ₐ[k] Matrix (Fin m) (Fin m) k) (hρ : Function.Surjective ρ)
    (hσ : Function.Surjective σ)
    (hker : TwoSidedIdeal.ker ρ.toRingHom = TwoSidedIdeal.ker σ.toRingHom) :
    Matrix (Fin n) (Fin n) k ≃ₐ[k] Matrix (Fin m) (Fin m) k := by
  let I := TwoSidedIdeal.ker ρ.toRingHom
  let fσ := quotientLiftₐ I σ (fun _ hx ↦ (TwoSidedIdeal.mem_ker (f := σ.toRingHom)).mp (hker ▸ hx))
  have hbijσ : Function.Bijective fσ := ⟨fun x y hxy ↦ by
    rcases quotientMkₐ_surjective (A := k) I x with ⟨a, rfl⟩
    rcases quotientMkₐ_surjective (A := k) I y with ⟨b, rfl⟩
    rw [quotientLiftₐ_mk, quotientLiftₐ_mk] at hxy
    have hsub : a - b ∈ I := by
      rw [show I = TwoSidedIdeal.ker σ.toRingHom from hker, TwoSidedIdeal.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy
    have hq := (quotientMkₐ_eq_zero_iff (A := k) I).mpr hsub
    rwa [map_sub, sub_eq_zero] at hq,
    fun M ↦ by rcases hσ M with ⟨a, rfl⟩; exact ⟨quotientMkₐ k I a, quotientLiftₐ_mk _ _ _ a⟩⟩
  exact (quotientEquivMatrixOfSurj ρ hρ).symm.trans (AlgEquiv.ofBijective fσ hbijσ)

private lemma matrixEquivOfKerEq_apply {n m : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (σ : R →ₐ[k] Matrix (Fin m) (Fin m) k) (hρ : Function.Surjective ρ)
    (hσ : Function.Surjective σ)
    (hker : TwoSidedIdeal.ker ρ.toRingHom = TwoSidedIdeal.ker σ.toRingHom) (r : R) :
    matrixEquivOfKerEq ρ σ hρ hσ hker (ρ r) = σ r := by
  let I := TwoSidedIdeal.ker ρ.toRingHom
  have h1 : (quotientEquivMatrixOfSurj ρ hρ).symm (ρ r) = quotientMkₐ k I r := by
    apply (quotientEquivMatrixOfSurj ρ hρ).injective
    rw [AlgEquiv.apply_symm_apply]; exact (quotientLiftₐ_mk I ρ _ r).symm
  change quotientLiftₐ I σ _ ((quotientEquivMatrixOfSurj ρ hρ).symm (ρ r)) = σ r
  rw [h1, quotientLiftₐ_mk]

private lemma quotient_matrix_finrank_eq {n m : ℕ}
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (σ : R →ₐ[k] Matrix (Fin m) (Fin m) k)
    (hρ : Function.Surjective ρ) (hσ : Function.Surjective σ)
    (hker : TwoSidedIdeal.ker ρ.toRingHom = TwoSidedIdeal.ker σ.toRingHom) : n = m := by
  have hfr := (matrixEquivOfKerEq ρ σ hρ hσ hker).toLinearEquiv.finrank_eq
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hfr
  nlinarith

/-- If two surjective matrix representations `ρ : R →ₐ[k] M_n(k)` and `σ : R →ₐ[k] M_m(k)`
(`0 < n`) have the same two-sided kernel, then there exists a `k`-linear isomorphism
`φ : (Fin n → k) ≃ₗ[k] (Fin m → k)` intertwining the `R`-actions (`φ (ρ r *ᵥ v) = σ r *ᵥ φ v`). -/
theorem exists_linearEquiv_intertwining_matrixRep_of_ker_eq {n m : ℕ} (hn : 0 < n)
    (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (σ : R →ₐ[k] Matrix (Fin m) (Fin m) k)
    (hρ : Function.Surjective ρ) (hσ : Function.Surjective σ)
    (hker : TwoSidedIdeal.ker ρ.toRingHom = TwoSidedIdeal.ker σ.toRingHom) :
    ∃ φ : (Fin n → k) ≃ₗ[k] (Fin m → k),
      ∀ (r : R) (v : Fin n → k), φ (ρ r *ᵥ v) = σ r *ᵥ φ v := by
  have hnm : n = m := quotient_matrix_finrank_eq ρ σ hρ hσ hker
  subst hnm
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let e := matrixEquivOfKerEq ρ σ hρ hσ hker
  let instMod₁ : Module (Matrix (Fin n) (Fin n) k) (Fin n → k) := inferInstance
  have instTower₁ : @IsScalarTower k (Matrix (Fin n) (Fin n) k) (Fin n → k) _ instMod₁.toSMul _ :=
    inferInstance
  let M₂ := Fin n → k
  let instMod₂ : Module (Matrix (Fin n) (Fin n) k) M₂ := Module.compHom M₂ e.toRingHom
  have instTower₂ : @IsScalarTower k (Matrix (Fin n) (Fin n) k) M₂ _ instMod₂.toSMul _ :=
    ⟨fun c A v ↦ by change e (c • A) *ᵥ v = c • (e A *ᵥ v); rw [map_smul, Matrix.smul_mulVec]⟩
  rcases @IsSimpleRing.nonempty_linearEquiv_of_finrank_eq (Matrix (Fin n) (Fin n) k) _ _ k _ _
      (Fin n → k) _ _ instMod₁ instTower₁ _ M₂ _ _ instMod₂ instTower₂ _ rfl with ⟨φ⟩
  let ψ : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun c v ↦ by
        have hsmul := φ.map_smul (c • (1 : Matrix (Fin n) (Fin n) k)) v
        change φ ((c • (1 : Matrix (Fin n) (Fin n) k)) *ᵥ v) =
          e (c • (1 : Matrix (Fin n) (Fin n) k)) *ᵥ φ v at hsmul
        simpa [Matrix.smul_mulVec, Matrix.one_mulVec, map_smul, map_one] using hsmul }
  refine ⟨LinearEquiv.ofBijective ψ φ.bijective, fun r v ↦ ?_⟩
  have hsmul := φ.map_smul (ρ r) v
  change φ (ρ r *ᵥ v) = e (ρ r) *ᵥ φ v at hsmul
  rwa [matrixEquivOfKerEq_apply ρ σ hρ hσ hker r] at hsmul

private lemma exists_ker_eq_of_iInf_eq {r s : ℕ} {d : Fin r → ℕ} {e : Fin s → ℕ}
    (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (σ : ∀ j : Fin s, R →ₐ[k] Matrix (Fin (e j)) (Fin (e j)) k)
    (hρ : ∀ i, Function.Surjective (ρ i)) (hσ : ∀ j, Function.Surjective (σ j))
    (hρ_dist : Pairwise fun i₁ i₂ ↦
      TwoSidedIdeal.ker (ρ i₁).toRingHom ≠ TwoSidedIdeal.ker (ρ i₂).toRingHom)
    (hσ_dist : Pairwise fun j₁ j₂ ↦
      TwoSidedIdeal.ker (σ j₁).toRingHom ≠ TwoSidedIdeal.ker (σ j₂).toRingHom)
    (hiInf : (⨅ i : Fin r, TwoSidedIdeal.ker (ρ i).toRingHom) =
      ⨅ j : Fin s, TwoSidedIdeal.ker (σ j).toRingHom) (i : Fin r) :
    ∃ j : Fin s, TwoSidedIdeal.ker (ρ i).toRingHom = TwoSidedIdeal.ker (σ j).toRingHom := by
  let I := ⨅ l : Fin r, TwoSidedIdeal.ker (ρ l).toRingHom
  let eρ := quotientEquivPiMatrixOfKer hd ρ hρ hρ_dist I rfl
  let eσ := quotientEquivPiMatrixOfKer he σ hσ hσ_dist I hiInf
  let ψ := eρ.toRingEquiv.symm.trans eσ.toRingEquiv
  let Mρ : TwoSidedIdeal (∀ l : Fin r, Matrix (Fin (d l)) (Fin (d l)) k) :=
    TwoSidedIdeal.ker (Pi.evalRingHom (fun l ↦ Matrix (Fin (d l)) (Fin (d l)) k) i)
  let Mσ := ψ.mapTwoSidedIdeal Mρ
  rcases (isCoatom_piMatrix_iff he Mσ).mp
    ((ψ.mapTwoSidedIdeal.isCoatom_iff Mρ).mpr ((isCoatom_piMatrix_iff hd Mρ).mpr ⟨i, rfl⟩)) with
    ⟨j, hj⟩
  refine ⟨j, ?_⟩; ext x
  have h1 : x ∈ TwoSidedIdeal.ker (ρ i).toRingHom ↔ eρ (quotientMkₐ k I x) ∈ Mρ := by
    simp only [Mρ, TwoSidedIdeal.mem_ker, Pi.evalRingHom_apply]
    rw [quotientEquivPiMatrixOfKer_mk]; rfl
  have h2 : eρ (quotientMkₐ k I x) ∈ Mρ ↔ eσ (quotientMkₐ k I x) ∈ Mσ := by
    simp only [Mσ, RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap, ψ,
      RingEquiv.symm_trans_apply, RingEquiv.symm_symm, AlgEquiv.coe_toRingEquiv]
    change eρ (quotientMkₐ k I x) ∈ Mρ ↔
      eρ (eσ.toRingEquiv.symm (eσ.toRingEquiv (quotientMkₐ k I x))) ∈ Mρ
    rw [RingEquiv.symm_apply_apply]
  have h3 : eσ (quotientMkₐ k I x) ∈ Mσ ↔ x ∈ TwoSidedIdeal.ker (σ j).toRingHom := by
    rw [hj]; simp only [TwoSidedIdeal.mem_ker, Pi.evalRingHom_apply]
    rw [quotientEquivPiMatrixOfKer_mk]; rfl
  exact h1.trans (h2.trans h3)

/-- **Weighted Brauer–Nesbitt / Chenevier uniqueness**: two weighted products of surjective
matrix representations with positive dimensions, positive multiplicities, and pairwise distinct
kernels having the same underlying polynomial law agree up to a permutation in block count,
dimension, multiplicity, and two-sided kernel. -/
theorem uniqueness_finProd_pow_ofMatrixRep {r s : ℕ} {d m : Fin r → ℕ} {e n : Fin s → ℕ}
    (hd : ∀ i, 0 < d i) (hm : ∀ i, 0 < m i) (he : ∀ j, 0 < e j) (hn : ∀ j, 0 < n j)
    (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (σ : ∀ j : Fin s, R →ₐ[k] Matrix (Fin (e j)) (Fin (e j)) k)
    (hρ : ∀ i, Function.Surjective (ρ i)) (hσ : ∀ j, Function.Surjective (σ j))
    (hρ_dist : Pairwise fun i₁ i₂ ↦
      TwoSidedIdeal.ker (ρ i₁).toRingHom ≠ TwoSidedIdeal.ker (ρ i₂).toRingHom)
    (hσ_dist : Pairwise fun j₁ j₂ ↦
      TwoSidedIdeal.ker (σ j₁).toRingHom ≠ TwoSidedIdeal.ker (σ j₂).toRingHom)
    (heq : (finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow (m i))).toPolynomialLaw =
      (finProd (fun j : Fin s ↦ (ofMatrixRep (σ j)).pow (n j))).toPolynomialLaw) :
    r = s ∧ ∃ π : Fin r ≃ Fin s, ∀ i : Fin r,
      d i = e (π i) ∧ m i = n (π i) ∧
      TwoSidedIdeal.ker (ρ i).toRingHom = TwoSidedIdeal.ker (σ (π i)).toRingHom := by
  classical
  let Dρ := finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow (m i))
  let Dσ := finProd (fun j : Fin s ↦ (ofMatrixRep (σ j)).pow (n j))
  have hiInf : (⨅ i : Fin r, TwoSidedIdeal.ker (ρ i).toRingHom) =
      ⨅ j : Fin s, TwoSidedIdeal.ker (σ j).toRingHom := by
    rw [← kerIdeal_finProd_pow_ofMatrixRep hd hm ρ hρ hρ_dist,
      ← kerIdeal_finProd_pow_ofMatrixRep he hn σ hσ hσ_dist]
    ext x; rw [mem_kerIdeal_iff, mem_kerIdeal_iff]; simp only [eval_def, heq]
  have hfwd := exists_ker_eq_of_iInf_eq hd he ρ σ hρ hσ hρ_dist hσ_dist hiInf
  have hbwd := exists_ker_eq_of_iInf_eq he hd σ ρ hσ hρ hσ_dist hρ_dist hiInf.symm
  let πFun := fun i ↦ Classical.choose (hfwd i)
  let πInv := fun j ↦ Classical.choose (hbwd j)
  have hπ_ker : ∀ i, TwoSidedIdeal.ker (ρ i).toRingHom = TwoSidedIdeal.ker (σ (πFun i)).toRingHom :=
    fun i ↦ Classical.choose_spec (hfwd i)
  have hπInv_ker : ∀ j, TwoSidedIdeal.ker (σ j).toRingHom =
      TwoSidedIdeal.ker (ρ (πInv j)).toRingHom := fun j ↦ Classical.choose_spec (hbwd j)
  let π : Fin r ≃ Fin s :=
    { toFun := πFun, invFun := πInv
      left_inv := fun i ↦ by
        by_contra hne; exact hρ_dist hne ((hπInv_ker (πFun i)).symm.trans (hπ_ker i).symm)
      right_inv := fun j ↦ by
        by_contra hne; exact hσ_dist hne ((hπ_ker (πInv j)).symm.trans (hπInv_ker j).symm) }
  refine ⟨by simpa [Fintype.card_fin] using Fintype.card_congr π, π, fun i ↦ ?_⟩
  have hki : TwoSidedIdeal.ker (ρ i).toRingHom = TwoSidedIdeal.ker (σ (π i)).toRingHom := hπ_ker i
  have hdi : d i = e (π i) := quotient_matrix_finrank_eq (ρ i) (σ (π i)) (hρ i) (hσ (π i)) hki
  let target : ∀ l : Fin r, Matrix (Fin (d l)) (Fin (d l)) k :=
    fun l ↦ if h : l = i then h ▸ (1 : Matrix (Fin (d i)) (Fin (d i)) k) else 0
  rcases surjective_piAlgHom_matrixRep hd ρ hρ hρ_dist target with ⟨u, hu⟩
  have hρ_i : ρ i u = 1 := by simpa [target] using congrFun hu i
  have hρ_ne : ∀ l : Fin r, l ≠ i → ρ l u = 0 := fun l hl ↦ by
    simpa [target, hl] using congrFun hu l
  have hσ_i : σ (π i) u = 1 := by
    have h1u : 1 - u ∈ TwoSidedIdeal.ker (ρ i).toRingHom := by
      rw [TwoSidedIdeal.mem_ker, map_sub, map_one]; change 1 - ρ i u = 0; rw [hρ_i, sub_self]
    rw [hki, TwoSidedIdeal.mem_ker, map_sub, map_one] at h1u; exact (sub_eq_zero.mp h1u).symm
  have hσ_ne : ∀ j : Fin s, j ≠ π i → σ j u = 0 := fun j hj ↦ by
    have hu_mem : u ∈ TwoSidedIdeal.ker (ρ (π.symm j)).toRingHom := by
      rw [TwoSidedIdeal.mem_ker]
      exact hρ_ne (π.symm j) (fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply]))
    have hkj := hπ_ker (π.symm j); rw [show πFun (π.symm j) = j from π.apply_symm_apply j] at hkj
    rw [hkj, TwoSidedIdeal.mem_ker] at hu_mem; exact hu_mem
  have hcp_one : ∀ (n₀ : ℕ) (f : R →ₐ[k] Matrix (Fin n₀) (Fin n₀) k),
      f u = 1 → (ofMatrixRep f).charpolyRev u = (1 - Polynomial.X : Polynomial k) ^ n₀ :=
    fun n₀ f hfu ↦ by
      rw [charpolyRev_ofMatrixRep, hfu, charpolyRev_def, ← TensorProduct.sub_tmul, eval_algebraMap,
        Fintype.card_fin]
  have hcp_zero : ∀ (n₀ : ℕ) (f : R →ₐ[k] Matrix (Fin n₀) (Fin n₀) k),
      f u = 0 → (ofMatrixRep f).charpolyRev u = 1 := fun n₀ f hfu ↦ by
    rw [charpolyRev_ofMatrixRep, hfu, charpolyRev_def, TensorProduct.tmul_zero, sub_zero]
    exact eval_one (ofMatrixDet k (Fin n₀)) (Polynomial k)
  have hcp_eq : (1 - Polynomial.X : Polynomial k) ^ (d i * m i) =
      (1 - Polynomial.X : Polynomial k) ^ (e (π i) * n (π i)) := by
    have heq_u : Dρ.charpolyRev u = Dσ.charpolyRev u := by
      rw [charpolyRev_def, charpolyRev_def, eval_def, eval_def]; simp only [Dρ, Dσ, heq]
    simp only [Dρ, Dσ, charpolyRev_finProd, charpolyRev_powLaw] at heq_u
    rw [Finset.prod_eq_single i (fun l _ hli ↦ by rw [hcp_zero _ _ (hρ_ne l hli), one_pow])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.prod_eq_single (π i) (fun j _ hji ↦ by rw [hcp_zero _ _ (hσ_ne j hji), one_pow])
        (fun hπi ↦ absurd (Finset.mem_univ (π i)) hπi),
      hcp_one _ _ hρ_i, hcp_one _ _ hσ_i, ← pow_mul, ← pow_mul] at heq_u
    exact heq_u
  have hdeg1 : (1 - Polynomial.X : Polynomial k).natDegree = 1 := by
    simpa using natDegree_one_sub_C_mul_X (k := k) one_ne_zero
  have hdeg_eq := congrArg Polynomial.natDegree hcp_eq
  simp only [Polynomial.natDegree_pow, hdeg1, mul_one, ← hdi] at hdeg_eq
  exact ⟨hdi, Nat.eq_of_mul_eq_mul_left (hd i) hdeg_eq, hki⟩

/-- **Multiplicity-free Brauer–Nesbitt / Chenevier uniqueness** for `ofMatrixRep` over an
arbitrary field `k`. -/
theorem uniqueness_finProd_ofMatrixRep {r s : ℕ} {d : Fin r → ℕ} {e : Fin s → ℕ}
    (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (ρ : ∀ i : Fin r, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k)
    (σ : ∀ j : Fin s, R →ₐ[k] Matrix (Fin (e j)) (Fin (e j)) k)
    (hρ : ∀ i, Function.Surjective (ρ i)) (hσ : ∀ j, Function.Surjective (σ j))
    (hρ_dist : Pairwise fun i₁ i₂ ↦
      TwoSidedIdeal.ker (ρ i₁).toRingHom ≠ TwoSidedIdeal.ker (ρ i₂).toRingHom)
    (hσ_dist : Pairwise fun j₁ j₂ ↦
      TwoSidedIdeal.ker (σ j₁).toRingHom ≠ TwoSidedIdeal.ker (σ j₂).toRingHom)
    (heq : (finProd (fun i : Fin r ↦ ofMatrixRep (ρ i))).toPolynomialLaw =
      (finProd (fun j : Fin s ↦ ofMatrixRep (σ j))).toPolynomialLaw) :
    r = s ∧ ∃ π : Fin r ≃ Fin s, ∀ i : Fin r,
      d i = e (π i) ∧
      TwoSidedIdeal.ker (ρ i).toRingHom = TwoSidedIdeal.ker (σ (π i)).toRingHom := by
  have heq1 : (finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow 1)).toPolynomialLaw =
      (finProd (fun j : Fin s ↦ (ofMatrixRep (σ j)).pow 1)).toPolynomialLaw := by
    have h1 : finProd (fun i : Fin r ↦ (ofMatrixRep (ρ i)).pow 1) =
        (finProd (fun i : Fin r ↦ ofMatrixRep (ρ i))).castDegree (by simp) :=
      ext_eval fun _ _ _ _ ↦ by simp
    have h2 : finProd (fun j : Fin s ↦ (ofMatrixRep (σ j)).pow 1) =
        (finProd (fun j : Fin s ↦ ofMatrixRep (σ j))).castDegree (by simp) :=
      ext_eval fun _ _ _ _ ↦ by simp
    rw [h1, h2, toPolynomialLaw_castDegree, toPolynomialLaw_castDegree, heq]
  rcases uniqueness_finProd_pow_ofMatrixRep hd (fun _ ↦ Nat.one_pos) he (fun _ ↦ Nat.one_pos)
    ρ σ hρ hσ hρ_dist hσ_dist heq1 with ⟨hrs, π, hπ⟩
  exact ⟨hrs, π, fun i ↦ ⟨(hπ i).1, (hπ i).2.2⟩⟩

end NoncommCRT

end

end PolynomialLaw.DeterminantLaw
