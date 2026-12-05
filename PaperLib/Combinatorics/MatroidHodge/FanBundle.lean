module

public import PaperLib.Combinatorics.MatroidHodge.FanProd

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Extensions and Projective-Line Bundles of Simplicial Fans

Develops the graded quadratic extension `QuadExt A q ≃ A[z] / (z² - q)` and the `ℙ¹`-bundle
fan `SimplicialFan.p1Bundle B c`, establishing:

- Graded algebra structure and rescaling equivalence `QuadExt.scaleEquiv`.
- Balancing preservation `SimplicialFan.IsBalanced.p1Bundle`.
- The graded algebra isomorphism `SimplicialFan.p1BundleAlgEquiv` between
  `(B.p1Bundle c).ChowRing` and `QuadExt B.ChowRing (p1BundleQ B c)`.
- The top-degree pushforward formula `SimplicialFan.balancedDeg_p1Bundle`.
- Trivialization `p1BundleZeroIso`, star classifications `p1StarInrIso` and
  `exists_p1StarInlIso`, and existence of ample classes `IsAmple.p1Bundle_add_smul`.
-/

@[expose] public section

open scoped DirectSum

/-! ### 1. Graded Quadratic Extensions `A[z] / (z² - q)` -/

/-- The quadratic extension `A[z] / (z² - q)` represented as ordered pairs `(a, b)` standing for
`a + b z` with `(a₁, b₁) * (a₂, b₂) = (a₁ a₂ + q b₁ b₂, a₁ b₂ + b₁ a₂)`. -/
@[ext]
structure QuadExt (A : Type*) (q : A) where
  /-- Base component (coefficient of `1`). -/
  fst : A
  /-- Fiber component (coefficient of `z`). -/
  snd : A

namespace QuadExt

section RingStruct
variable {A : Type*} [CommRing A] {q : A}

instance : Zero (QuadExt A q) := ⟨⟨0, 0⟩⟩

instance : One (QuadExt A q) := ⟨⟨1, 0⟩⟩

instance : Add (QuadExt A q) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

instance : Neg (QuadExt A q) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

instance : Sub (QuadExt A q) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

instance : Mul (QuadExt A q) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst + q * (x.snd * y.snd), x.fst * y.snd + x.snd * y.fst⟩⟩

@[simp] lemma zero_fst : (0 : QuadExt A q).fst = 0 := rfl

@[simp] lemma zero_snd : (0 : QuadExt A q).snd = 0 := rfl

@[simp] lemma one_fst : (1 : QuadExt A q).fst = 1 := rfl

@[simp] lemma one_snd : (1 : QuadExt A q).snd = 0 := rfl

@[simp] lemma add_fst (x y : QuadExt A q) : (x + y).fst = x.fst + y.fst := rfl

@[simp] lemma add_snd (x y : QuadExt A q) : (x + y).snd = x.snd + y.snd := rfl

@[simp] lemma neg_fst (x : QuadExt A q) : (-x).fst = -x.fst := rfl

@[simp] lemma neg_snd (x : QuadExt A q) : (-x).snd = -x.snd := rfl

@[simp] lemma sub_fst (x y : QuadExt A q) : (x - y).fst = x.fst - y.fst := rfl

@[simp] lemma sub_snd (x y : QuadExt A q) : (x - y).snd = x.snd - y.snd := rfl

@[simp] lemma mul_fst (x y : QuadExt A q) :
    (x * y).fst = x.fst * y.fst + q * (x.snd * y.snd) := rfl

@[simp] lemma mul_snd (x y : QuadExt A q) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

instance : CommRing (QuadExt A q) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

@[simp] lemma sum_fst {ι : Type*} (s : Finset ι) (f : ι → QuadExt A q) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_fst, ih, Finset.sum_insert ha]

@[simp] lemma sum_snd {ι : Type*} (s : Finset ι) (f : ι → QuadExt A q) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_snd, ih, Finset.sum_insert ha]

/-- The quadratic generator `z = (0, 1) ∈ QuadExt A q` with `z² = baseHom q`. -/
def gen (q : A) : QuadExt A q := ⟨0, 1⟩

@[simp] lemma gen_fst : (gen q).fst = 0 := rfl

@[simp] lemma gen_snd : (gen q).snd = 1 := rfl

end RingStruct

section AlgebraStruct
variable {A : Type*} [CommRing A] [Algebra ℝ A] {q : A}

instance : SMul ℝ (QuadExt A q) := ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

@[simp] lemma smul_fst (r : ℝ) (x : QuadExt A q) : (r • x).fst = r • x.fst := rfl

@[simp] lemma smul_snd (r : ℝ) (x : QuadExt A q) : (r • x).snd = r • x.snd := rfl

instance : Algebra ℝ (QuadExt A q) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℝ A r, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun r s ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun r s ↦ by ext <;> simp }
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by ext <;> simp [Algebra.smul_def]

@[simp] lemma algebraMap_fst (r : ℝ) :
    (algebraMap ℝ (QuadExt A q) r).fst = algebraMap ℝ A r := rfl

@[simp] lemma algebraMap_snd (r : ℝ) : (algebraMap ℝ (QuadExt A q) r).snd = 0 := rfl

/-- Inclusion of `A` into `QuadExt A q` as `(a, 0)`. -/
def baseHom (q : A) : A →ₐ[ℝ] QuadExt A q where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  commutes' _ := rfl

@[simp] lemma baseHom_fst (a : A) : (baseHom q a).fst = a := rfl

@[simp] lemma baseHom_snd (a : A) : (baseHom q a).snd = 0 := rfl

lemma gen_sq : gen q * gen q = baseHom q q := by
  ext <;> simp

/-- Rescaling isomorphism `QuadExt A (s² • q) ≃ₐ[ℝ] QuadExt A q` sending
`(a, b) ↦ (a, s • b)` for any nonzero `s : ℝ`. -/
noncomputable def scaleEquiv (q : A) (s : ℝ) (hs : s ≠ 0) :
    QuadExt A ((s ^ 2) • q) ≃ₐ[ℝ] QuadExt A q where
  toFun x := ⟨x.fst, s • x.snd⟩
  invFun y := ⟨y.fst, s⁻¹ • y.snd⟩
  left_inv x := by ext <;> simp [inv_smul_smul₀ hs]
  right_inv y := by ext <;> simp [smul_inv_smul₀ hs]
  map_mul' x y := by
    ext
    · simp only [mul_fst, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
    · simp only [mul_snd, smul_add, mul_smul_comm, smul_mul_assoc]
  map_add' x y := by ext <;> simp [smul_add]
  commutes' r := by ext <;> simp

@[simp] lemma scaleEquiv_fst (s : ℝ) (hs : s ≠ 0) (x : QuadExt A ((s ^ 2) • q)) :
    (scaleEquiv q s hs x).fst = x.fst := rfl

@[simp] lemma scaleEquiv_snd (s : ℝ) (hs : s ≠ 0) (x : QuadExt A ((s ^ 2) • q)) :
    (scaleEquiv q s hs x).snd = s • x.snd := rfl

/-- The degree-`k` graded piece of `QuadExt A q`: `(𝒜 0, 0)` for `k = 0`, and
`(𝒜 (m + 1), 𝒜 m)` for `k = m + 1`. -/
def piece (𝒜 : ℕ → Submodule ℝ A) (q : A) : ℕ → Submodule ℝ (QuadExt A q)
  | 0 =>
    { carrier := {x | x.fst ∈ 𝒜 0 ∧ x.snd = 0}
      add_mem' := fun hx hy ↦ ⟨(𝒜 0).add_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨(𝒜 0).zero_mem, rfl⟩
      smul_mem' := fun r _ hx ↦ ⟨(𝒜 0).smul_mem r hx.1, by simp [hx.2]⟩ }
  | k + 1 =>
    { carrier := {x | x.fst ∈ 𝒜 (k + 1) ∧ x.snd ∈ 𝒜 k}
      add_mem' := fun hx hy ↦ ⟨(𝒜 (k + 1)).add_mem hx.1 hy.1, (𝒜 k).add_mem hx.2 hy.2⟩
      zero_mem' := ⟨(𝒜 (k + 1)).zero_mem, (𝒜 k).zero_mem⟩
      smul_mem' := fun r _ hx ↦ ⟨(𝒜 (k + 1)).smul_mem r hx.1, (𝒜 k).smul_mem r hx.2⟩ }

@[simp] lemma mem_piece_zero {𝒜 : ℕ → Submodule ℝ A} {x : QuadExt A q} :
    x ∈ piece 𝒜 q 0 ↔ x.fst ∈ 𝒜 0 ∧ x.snd = 0 := Iff.rfl

@[simp] lemma mem_piece_succ {𝒜 : ℕ → Submodule ℝ A} {k : ℕ} {x : QuadExt A q} :
    x ∈ piece 𝒜 q (k + 1) ↔ x.fst ∈ 𝒜 (k + 1) ∧ x.snd ∈ 𝒜 k := Iff.rfl

lemma scaleEquiv_mem_piece {𝒜 : ℕ → Submodule ℝ A} (s : ℝ) (hs : s ≠ 0) {k : ℕ}
    {x : QuadExt A ((s ^ 2) • q)} :
    scaleEquiv q s hs x ∈ piece 𝒜 q k ↔ x ∈ piece 𝒜 ((s ^ 2) • q) k := by
  cases k with
  | zero =>
    simp only [mem_piece_zero, scaleEquiv_fst, scaleEquiv_snd, smul_eq_zero, hs, false_or]
  | succ m =>
    simp only [mem_piece_succ, scaleEquiv_fst, scaleEquiv_snd]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ by simpa [inv_smul_smul₀ hs] using (𝒜 m).smul_mem s⁻¹ h,
        fun h ↦ (𝒜 m).smul_mem s h⟩

/-- Linear equivalence `piece 𝒜 q 0 ≃ₗ[ℝ] 𝒜 0`. -/
def pieceZeroEquiv (𝒜 : ℕ → Submodule ℝ A) (q : A) :
    piece 𝒜 q 0 ≃ₗ[ℝ] 𝒜 0 where
  toFun x := ⟨x.1.fst, x.2.1⟩
  invFun a := ⟨⟨a.1, 0⟩, a.2, rfl⟩
  left_inv x := Subtype.ext (QuadExt.ext rfl x.2.2.symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence `piece 𝒜 q (k + 1) ≃ₗ[ℝ] 𝒜 (k + 1) × 𝒜 k`. -/
def pieceSuccEquiv (𝒜 : ℕ → Submodule ℝ A) (q : A) (k : ℕ) :
    piece 𝒜 q (k + 1) ≃ₗ[ℝ] 𝒜 (k + 1) × 𝒜 k where
  toFun x := (⟨x.1.fst, x.2.1⟩, ⟨x.1.snd, x.2.2⟩)
  invFun p := ⟨⟨p.1.1, p.2.1⟩, p.1.2, p.2.2⟩
  left_inv _ := Subtype.ext (QuadExt.ext rfl rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalPiece (𝒜 : ℕ → Submodule ℝ A) (q : A)
    [∀ k, FiniteDimensional ℝ (𝒜 k)] (k : ℕ) :
    FiniteDimensional ℝ (piece 𝒜 q k) := by
  cases k with
  | zero => exact (pieceZeroEquiv 𝒜 q).symm.finiteDimensional
  | succ m => exact (pieceSuccEquiv 𝒜 q m).symm.finiteDimensional

lemma piece_gradedMonoid {𝒜 : ℕ → Submodule ℝ A} [SetLike.GradedMonoid 𝒜]
    (hq : q ∈ 𝒜 2) : SetLike.GradedMonoid (piece 𝒜 q) where
  one_mem := ⟨SetLike.GradedOne.one_mem, rfl⟩
  mul_mem i j x y hx hy := by
    cases i with
    | zero =>
      cases j with
      | zero =>
        refine ⟨?_, by simp [hx.2, hy.2]⟩
        simpa [hx.2, hy.2] using SetLike.GradedMul.mul_mem hx.1 hy.1
      | succ n =>
        refine ⟨?_, ?_⟩
        · simpa [hx.2] using SetLike.GradedMul.mul_mem hx.1 hy.1
        · simpa [hx.2] using SetLike.GradedMul.mul_mem hx.1 hy.2
    | succ m =>
      cases j with
      | zero =>
        refine ⟨?_, ?_⟩
        · simpa [hy.2] using SetLike.GradedMul.mul_mem hx.1 hy.1
        · simpa [hy.2] using SetLike.GradedMul.mul_mem hx.2 hy.1
      | succ n =>
        have h1 : x.fst * y.fst ∈ 𝒜 (m + 1 + (n + 1)) :=
          SetLike.GradedMul.mul_mem hx.1 hy.1
        have h2 : q * (x.snd * y.snd) ∈ 𝒜 (m + 1 + (n + 1)) := by
          have hm := SetLike.GradedMul.mul_mem hq (SetLike.GradedMul.mul_mem hx.2 hy.2)
          have hdeg : 2 + (m + n) = m + 1 + (n + 1) := by omega
          exact hdeg ▸ hm
        have h3 : x.fst * y.snd ∈ 𝒜 (m + 1 + n) :=
          SetLike.GradedMul.mul_mem hx.1 hy.2
        have h4 : x.snd * y.fst ∈ 𝒜 (m + 1 + n) := by
          have hm := SetLike.GradedMul.mul_mem hx.2 hy.1
          have hdeg : m + (n + 1) = m + 1 + n := by omega
          exact hdeg ▸ hm
        exact ⟨(𝒜 _).add_mem h1 h2, (𝒜 _).add_mem h3 h4⟩

/-- Graded algebra structure on `QuadExt A q` induced by a graded algebra `𝒜` on `A` and
a degree-`2` element `q ∈ 𝒜 2`. -/
@[instance_reducible]
noncomputable def gradedAlgebraPiece (𝒜 : ℕ → Submodule ℝ A) [GradedAlgebra 𝒜]
    (hq : q ∈ 𝒜 2) : GradedAlgebra (piece 𝒜 q) := by
  let gm : SetLike.GradedMonoid (piece 𝒜 q) := piece_gradedMonoid hq
  let embFst (k : ℕ) : 𝒜 k →+ piece 𝒜 q k :=
    match k with
    | 0 =>
      { toFun := fun a ↦ ⟨⟨a.1, 0⟩, a.2, rfl⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ Subtype.ext (QuadExt.ext rfl (add_zero 0).symm) }
    | m + 1 =>
      { toFun := fun a ↦ ⟨⟨a.1, 0⟩, a.2, (𝒜 m).zero_mem⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ Subtype.ext (QuadExt.ext rfl (add_zero 0).symm) }
  let embSnd (k : ℕ) : 𝒜 k →+ piece 𝒜 q (k + 1) :=
    { toFun := fun b ↦ ⟨⟨0, b.1⟩, (𝒜 (k + 1)).zero_mem, b.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subtype.ext (QuadExt.ext (add_zero 0).symm rfl) }
  let toFst : (⨁ k, 𝒜 k) →+ ⨁ j, piece 𝒜 q j :=
    DirectSum.toAddMonoid fun k ↦ (DirectSum.of (fun j ↦ piece 𝒜 q j) k).comp (embFst k)
  let toSnd : (⨁ k, 𝒜 k) →+ ⨁ j, piece 𝒜 q j :=
    DirectSum.toAddMonoid fun k ↦
      (DirectSum.of (fun j ↦ piece 𝒜 q j) (k + 1)).comp (embSnd k)
  let dec (x : QuadExt A q) : ⨁ k, piece 𝒜 q k :=
    toFst (DirectSum.decompose 𝒜 x.fst) + toSnd (DirectSum.decompose 𝒜 x.snd)
  have hdec_add : ∀ x y : QuadExt A q, dec (x + y) = dec x + dec y := fun x y ↦ by
    dsimp only [dec]
    rw [add_fst, add_snd, DirectSum.decompose_add, DirectSum.decompose_add, map_add, map_add]
    abel
  have hcoe_fst : ∀ d : ⨁ k, 𝒜 k,
      DirectSum.coeAddMonoidHom (piece 𝒜 q) (toFst d) =
        ⟨DirectSum.coeAddMonoidHom 𝒜 d, 0⟩ := by
    intro d
    refine DirectSum.induction_on d (by simp; rfl) (fun k a ↦ ?_) (fun u v hu hv ↦ ?_)
    · simp only [toFst, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
        DirectSum.coeAddMonoidHom_of]
      cases k <;> rfl
    · rw [map_add, map_add, map_add, hu, hv]; ext <;> simp
  have hcoe_snd : ∀ d : ⨁ k, 𝒜 k,
      DirectSum.coeAddMonoidHom (piece 𝒜 q) (toSnd d) =
        ⟨0, DirectSum.coeAddMonoidHom 𝒜 d⟩ := by
    intro d
    refine DirectSum.induction_on d (by simp; rfl) (fun k b ↦ ?_) (fun u v hu hv ↦ ?_)
    · simp only [toSnd, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
        DirectSum.coeAddMonoidHom_of]
      rfl
    · rw [map_add, map_add, map_add, hu, hv]; ext <;> simp
  have hdec_left : Function.LeftInverse (DirectSum.coeAddMonoidHom (piece 𝒜 q)) dec := by
    intro x
    simp only [dec, map_add, hcoe_fst, hcoe_snd]
    have h1 : DirectSum.coeAddMonoidHom 𝒜 (DirectSum.decompose 𝒜 x.fst) = x.fst :=
      DirectSum.Decomposition.left_inv (ℳ := 𝒜) x.fst
    have h2 : DirectSum.coeAddMonoidHom 𝒜 (DirectSum.decompose 𝒜 x.snd) = x.snd :=
      DirectSum.Decomposition.left_inv (ℳ := 𝒜) x.snd
    rw [h1, h2]
    ext <;> simp
  have hdec_of : ∀ (k : ℕ) (y : piece 𝒜 q k),
      dec y.1 = DirectSum.of (fun j ↦ piece 𝒜 q j) k y := by
    intro k y
    cases k with
    | zero =>
      dsimp only [dec]
      have hy2 : y.1.snd = 0 := y.2.2
      have h0 : toSnd (DirectSum.decompose 𝒜 y.1.snd) = 0 := by
        rw [hy2, DirectSum.decompose_zero, map_zero]
      rw [DirectSum.decompose_of_mem 𝒜 y.2.1, h0, add_zero]
      simp only [toFst, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
      congr 1
      exact Subtype.ext (QuadExt.ext rfl hy2.symm)
    | succ m =>
      simp only [dec, DirectSum.decompose_of_mem 𝒜 y.2.1, DirectSum.decompose_of_mem 𝒜 y.2.2,
        toFst, toSnd, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, ← map_add]
      congr 1; exact Subtype.ext (QuadExt.ext (add_zero _) (zero_add _))
  have hdec_right : Function.RightInverse (DirectSum.coeAddMonoidHom (piece 𝒜 q)) dec := by
    intro d
    refine DirectSum.induction_on d (by simp [dec])
      (fun k y ↦ by rw [DirectSum.coeAddMonoidHom_of]; exact hdec_of k y)
      (fun u v hu hv ↦ by rw [map_add, hdec_add, hu, hv])
  exact
    { toGradedMonoid := gm
      decompose' := dec
      left_inv := hdec_left
      right_inv := hdec_right }

end AlgebraStruct

end QuadExt

/-! ### 2. Projective-Line Bundle Fans `SimplicialFan.p1Bundle` -/

namespace SimplicialFan

section P1Bundle
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The `ℙ¹`-bundle fan over a simplicial fan `B` twisted by a divisor `c : V → ℝ`. Its cones
agree with `B.prod projLineFan`, while a linear form `f : V ⊕ Bool → ℝ` satisfies
`f (Sum.inr false) + f (Sum.inr true) = 0` and `(v ↦ f (Sum.inl v) - f (Sum.inr true) * c v)`
lies in `B.linForms`. -/
def p1Bundle (B : SimplicialFan V) (c : V → ℝ) : SimplicialFan (V ⊕ Bool) where
  dim := B.dim + 1
  cones := (B.prod projLineFan).cones
  empty_mem := (B.prod projLineFan).empty_mem
  singleton_mem := (B.prod projLineFan).singleton_mem
  down_closed := (B.prod projLineFan).down_closed
  card_le_dim := (B.prod projLineFan).card_le_dim
  pure := (B.prod projLineFan).pure
  linForms :=
    { carrier := {f : V ⊕ Bool → ℝ |
        f (Sum.inr false) + f (Sum.inr true) = 0 ∧
        (fun v ↦ f (Sum.inl v) - f (Sum.inr true) * c v) ∈ B.linForms}
      add_mem' := fun {f g} hf hg ↦ by
        refine ⟨by simp only [Pi.add_apply]; linarith [hf.1, hg.1], ?_⟩
        have hEq : (fun v ↦ (f + g) (Sum.inl v) - (f + g) (Sum.inr true) * c v) =
            (fun v ↦ f (Sum.inl v) - f (Sum.inr true) * c v) +
              (fun v ↦ g (Sum.inl v) - g (Sum.inr true) * c v) := by
          ext v; simp only [Pi.add_apply]; ring
        rw [hEq]
        exact B.linForms.add_mem hf.2 hg.2
      zero_mem' := by
        refine ⟨by simp, ?_⟩
        have hEq : (fun v ↦ (0 : V ⊕ Bool → ℝ) (Sum.inl v) -
            (0 : V ⊕ Bool → ℝ) (Sum.inr true) * c v) = 0 := by ext v; simp
        rw [hEq]; exact B.linForms.zero_mem
      smul_mem' := fun r {f} hf ↦ by
        refine ⟨by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination r * hf.1, ?_⟩
        have hEq : (fun v ↦ (r • f) (Sum.inl v) - (r • f) (Sum.inr true) * c v) =
            r • (fun v ↦ f (Sum.inl v) - f (Sum.inr true) * c v) := by
          ext v; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hEq]
        exact B.linForms.smul_mem r hf.2 }
  simplicial {σ} hσ w := by
    rw [mem_prod_cones_iff] at hσ
    let a : ℝ :=
      if Sum.inr true ∈ σ then w (Sum.inr true)
      else if Sum.inr false ∈ σ then -w (Sum.inr false)
      else 0
    obtain ⟨g, hg, hgw⟩ := B.simplicial hσ.1 (fun v ↦ w (Sum.inl v) - a * c v)
    refine ⟨Sum.elim (fun v ↦ g v + a * c v) (fun b ↦ if b then a else -a), ?_, ?_⟩
    · refine ⟨by simp, ?_⟩
      simpa using hg
    · intro x hx
      cases x with
      | inl v =>
        simp only [Sum.elim_inl]
        rw [hgw v (mem_leftPart.mpr hx)]; ring
      | inr b =>
        cases b with
        | true =>
          simp only [Sum.elim_inr, ↓reduceIte, a, hx]
        | false =>
          have hnt : Sum.inr true ∉ σ := by
            intro ht
            have hsub : ({false, true} : Finset Bool) ⊆ rightPart σ := by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact mem_rightPart.mpr hx
              · rw [Finset.mem_singleton.mp hy']; exact mem_rightPart.mpr ht
            have hle := projLineFan.card_le_dim hσ.2
            have hcard : 2 ≤ (rightPart σ).card := by
              have h2 : ({false, true} : Finset Bool).card = 2 := by decide
              rw [← h2]; exact Finset.card_le_card hsub
            rw [projLineFan_dim] at hle; omega
          simp only [Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, a, hnt, hx, neg_neg]

@[simp] lemma p1Bundle_dim (B : SimplicialFan V) (c : V → ℝ) :
    (B.p1Bundle c).dim = B.dim + 1 := rfl

@[simp] lemma mem_p1Bundle_cones_iff (B : SimplicialFan V) (c : V → ℝ)
    {σ : Finset (V ⊕ Bool)} :
    σ ∈ (B.p1Bundle c).cones ↔
      leftPart σ ∈ B.cones ∧ rightPart σ ∈ projLineFan.cones :=
  mem_prod_cones_iff B projLineFan

@[simp] lemma mem_p1Bundle_linForms_iff (B : SimplicialFan V) (c : V → ℝ)
    {f : V ⊕ Bool → ℝ} :
    f ∈ (B.p1Bundle c).linForms ↔
      f (Sum.inr false) + f (Sum.inr true) = 0 ∧
      (fun v ↦ f (Sum.inl v) - f (Sum.inr true) * c v) ∈ B.linForms :=
  Iff.rfl

/-- Balancing is preserved by `ℙ¹`-bundles. -/
lemma IsBalanced.p1Bundle {B : SimplicialFan V} (hB : B.IsBalanced) (c : V → ℝ) :
    (B.p1Bundle c).IsBalanced := by
  intro τ hτ hcard f hf hfz
  rw [mem_p1Bundle_cones_iff] at hτ
  rw [mem_p1Bundle_linForms_iff] at hf
  have hleL := B.card_le_dim hτ.1
  have hleR := projLineFan.card_le_dim hτ.2
  rw [projLineFan_dim] at hleR
  have hsum : (leftPart τ).card + (rightPart τ).card = B.dim := by
    rw [← card_eq_card_leftPart_add_card_rightPart]; rw [p1Bundle_dim] at hcard; omega
  have hcases : ((leftPart τ).card = B.dim ∧ (rightPart τ).card = 0) ∨
      ((leftPart τ).card + 1 = B.dim ∧ (rightPart τ).card = 1) := by omega
  rcases hcases with ⟨hcL, hcR⟩ | ⟨hcL, hcR⟩
  · have hRempty : rightPart τ = ∅ := Finset.card_eq_zero.mp hcR
    have hfilt : (Finset.univ.filter fun x : V ⊕ Bool ↦
          x ∉ τ ∧ insert x τ ∈ (B.p1Bundle c).cones) =
        {Sum.inr false, Sum.inr true} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hx_not, hx_ins⟩
        rw [mem_p1Bundle_cones_iff] at hx_ins
        cases x with
        | inl v =>
          rw [leftPart_insert_inl] at hx_ins
          have hv : v ∉ leftPart τ := fun h ↦ hx_not (mem_leftPart.mp h)
          have hgt := B.card_le_dim hx_ins.1
          rw [Finset.card_insert_of_notMem hv, hcL] at hgt; omega
        | inr b => cases b <;> simp
      · rintro (rfl | rfl)
        · refine ⟨fun h ↦ by
            have := mem_rightPart.mpr h; rw [hRempty] at this; exact Finset.notMem_empty _ this,
            ?_⟩
          rw [mem_p1Bundle_cones_iff, leftPart_insert_inr, rightPart_insert_inr, hRempty]
          exact ⟨hτ.1, by rw [mem_projLineFan_cones_iff]; simp⟩
        · refine ⟨fun h ↦ by
            have := mem_rightPart.mpr h; rw [hRempty] at this; exact Finset.notMem_empty _ this,
            ?_⟩
          rw [mem_p1Bundle_cones_iff, leftPart_insert_inr, rightPart_insert_inr, hRempty]
          exact ⟨hτ.1, by rw [mem_projLineFan_cones_iff]; simp⟩
    rw [hfilt, Finset.sum_pair (by intro h; cases h)]
    exact hf.1
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcR
    have hbr : Sum.inr b ∈ τ := mem_rightPart.mp (by rw [hb]; exact Finset.mem_singleton_self b)
    have hfb : f (Sum.inr b) = 0 := hfz _ hbr
    have hft : f (Sum.inr true) = 0 := by cases b <;> linarith [hf.1, hfb]
    have hgf : (f ∘ Sum.inl) ∈ B.linForms := by
      convert hf.2 using 1; ext v; simp [hft]
    have hbalB := hB (leftPart τ) hτ.1 hcL (f ∘ Sum.inl) hgf
      (fun v hv ↦ hfz (Sum.inl v) (mem_leftPart.mp hv))
    rw [← hbalB]
    refine (Finset.sum_nbij Sum.inl ?_ (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_
      (fun _ _ ↦ rfl)).symm
    · intro v hv
      obtain ⟨hv_not, hv_ins⟩ := (Finset.mem_filter.mp hv).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_p1Bundle_cones_iff,
        leftPart_insert_inl, rightPart_insert_inl]
      exact ⟨fun h ↦ hv_not (mem_leftPart.mpr h), hv_ins, hτ.2⟩
    · intro x hx
      obtain ⟨hx_not, hx_ins⟩ := (Finset.mem_filter.mp hx).2
      cases x with
      | inl v =>
        rw [mem_p1Bundle_cones_iff, leftPart_insert_inl] at hx_ins
        exact ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun hv ↦ hx_not (mem_leftPart.mp hv), hx_ins.1⟩, rfl⟩
      | inr b' =>
        rw [mem_p1Bundle_cones_iff, rightPart_insert_inr] at hx_ins
        have hb' : b' ∉ rightPart τ := fun h ↦ hx_not (mem_rightPart.mp h)
        have hgt := projLineFan.card_le_dim hx_ins.2
        rw [Finset.card_insert_of_notMem hb', hcR, projLineFan_dim] at hgt; omega

/-! ### 3. Pullback, Fiber Class, and `QuadExt` Isomorphism -/

/-- Base pullback homomorphism `π^* : B.ChowRing →ₐ[ℝ] (B.p1Bundle c).ChowRing`. -/
noncomputable def p1BundleBaseHom (B : SimplicialFan V) (c : V → ℝ) :
    B.ChowRing →ₐ[ℝ] (B.p1Bundle c).ChowRing :=
  B.liftChowHom (fun v ↦ (B.p1Bundle c).rayClass (Sum.inl v))
    (fun τ hτ ↦ by
      have hnot : τ.map (inlEmb (V₂ := Bool)) ∉ (B.p1Bundle c).cones := by
        rw [mem_p1Bundle_cones_iff, leftPart_map_inl]; exact fun h ↦ hτ h.1
      have hprod : ∏ v ∈ τ, (B.p1Bundle c).rayClass (Sum.inl v) =
          (B.p1Bundle c).coneMonomial (τ.map inlEmb) := by
        rw [coneMonomial_def, Finset.prod_map]; rfl
      rw [hprod]
      exact (B.p1Bundle c).coneMonomial_eq_zero_of_notMem hnot)
    (fun g hg ↦ by
      have hmem : Sum.elim g (0 : Bool → ℝ) ∈ (B.p1Bundle c).linForms := by
        rw [mem_p1Bundle_linForms_iff]
        exact ⟨by simp, by simpa using hg⟩
      have hrel := (B.p1Bundle c).sum_smul_rayClass_eq_zero hmem
      rw [Fintype.sum_sum_type] at hrel
      simpa using hrel)

@[simp] lemma p1BundleBaseHom_rayClass (B : SimplicialFan V) (c : V → ℝ) (v : V) :
    p1BundleBaseHom B c (B.rayClass v) = (B.p1Bundle c).rayClass (Sum.inl v) :=
  B.liftChowHom_rayClass _ _ _ v

@[simp] lemma p1BundleBaseHom_coneMonomial (B : SimplicialFan V) (c : V → ℝ) (σ : Finset V) :
    p1BundleBaseHom B c (B.coneMonomial σ) =
      (B.p1Bundle c).coneMonomial (σ.map inlEmb) := by
  rw [p1BundleBaseHom, liftChowHom_coneMonomial, coneMonomial_def, Finset.prod_map]; rfl

lemma p1BundleBaseHom_mem_piece (B : SimplicialFan V) (c : V → ℝ) {k : ℕ} {x : B.ChowRing}
    (hx : x ∈ B.piece k) : p1BundleBaseHom B c x ∈ (B.p1Bundle c).piece k := by
  rw [B.piece_eq_span_coneMonomial k] at hx
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add]; exact ((B.p1Bundle c).piece k).add_mem ih₁ ih₂)
    (fun r _ _ ih ↦ by rw [map_smul]; exact ((B.p1Bundle c).piece k).smul_mem r ih) hx
  obtain ⟨σ, _, hcard, rfl⟩ := hy
  rw [p1BundleBaseHom_coneMonomial]
  have hc : (σ.map (inlEmb (V₂ := Bool))).card = k := by rw [Finset.card_map, hcard]
  exact hc ▸ (B.p1Bundle c).coneMonomial_mem_piece _

/-- The symmetric fiber divisor class `z = (1/2) (x_{false} + x_{true}) ∈ A¹(B.p1Bundle c)`. -/
noncomputable def p1BundleZ (B : SimplicialFan V) (c : V → ℝ) : (B.p1Bundle c).ChowRing :=
  (1 / 2 : ℝ) • ((B.p1Bundle c).rayClass (Sum.inr false) +
    (B.p1Bundle c).rayClass (Sum.inr true))

lemma p1BundleZ_mem_one (B : SimplicialFan V) (c : V → ℝ) :
    p1BundleZ B c ∈ (B.p1Bundle c).piece 1 :=
  ((B.p1Bundle c).piece 1).smul_mem _
    (((B.p1Bundle c).piece 1).add_mem
      ((B.p1Bundle c).rayClass_mem_one _) ((B.p1Bundle c).rayClass_mem_one _))

/-- The twist divisor class `γ = ∑ v, c v • x_v ∈ A¹(B)`. -/
noncomputable def p1BundleC1 (B : SimplicialFan V) (c : V → ℝ) : B.ChowRing :=
  ∑ v : V, c v • B.rayClass v

lemma p1BundleC1_mem_one (B : SimplicialFan V) (c : V → ℝ) :
    p1BundleC1 B c ∈ B.piece 1 :=
  Submodule.sum_mem _ fun v _ ↦ (B.piece 1).smul_mem _ (B.rayClass_mem_one v)

/-- The quadratic parameter `q = (1/4) • γ² ∈ A²(B)` of the `ℙ¹`-bundle Chow ring. -/
noncomputable def p1BundleQ (B : SimplicialFan V) (c : V → ℝ) : B.ChowRing :=
  (1 / 4 : ℝ) • (p1BundleC1 B c) ^ 2

lemma p1BundleQ_mem_two (B : SimplicialFan V) (c : V → ℝ) :
    p1BundleQ B c ∈ B.piece 2 := by
  rw [p1BundleQ, sq]
  exact (B.piece 2).smul_mem _
    (SetLike.GradedMul.mul_mem (p1BundleC1_mem_one B c) (p1BundleC1_mem_one B c))

/-- Linear relation along the `ℙ¹` fiber: `x_{false} - x_{true} = π^*(γ)`. -/
lemma p1Bundle_fiber_linear_rel (B : SimplicialFan V) (c : V → ℝ) :
    (B.p1Bundle c).rayClass (Sum.inr false) - (B.p1Bundle c).rayClass (Sum.inr true) =
      p1BundleBaseHom B c (p1BundleC1 B c) := by
  let f₀ : V ⊕ Bool → ℝ := Sum.elim c (fun b ↦ if b then (1 : ℝ) else -1)
  have hf₀ : f₀ ∈ (B.p1Bundle c).linForms := by
    rw [mem_p1Bundle_linForms_iff]
    refine ⟨by simp [f₀], ?_⟩
    have h0 : (fun v ↦ f₀ (Sum.inl v) - f₀ (Sum.inr true) * c v) = 0 := by
      ext v; simp [f₀]
    rw [h0]; exact B.linForms.zero_mem
  have hrel := (B.p1Bundle c).sum_smul_rayClass_eq_zero hf₀
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at hrel
  simp only [f₀, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, one_smul,
    neg_smul] at hrel
  have hbase : ∑ v : V, c v • (B.p1Bundle c).rayClass (Sum.inl v) =
      p1BundleBaseHom B c (p1BundleC1 B c) := by
    rw [p1BundleC1, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, p1BundleBaseHom_rayClass]
  rw [hbase] at hrel
  have h2 : p1BundleBaseHom B c (p1BundleC1 B c) +
      ((B.p1Bundle c).rayClass (Sum.inr true) - (B.p1Bundle c).rayClass (Sum.inr false)) = 0 := by
    rw [sub_eq_add_neg]; exact hrel
  exact eq_of_sub_eq_zero (by linear_combination -h2)

lemma p1Bundle_rayClass_false_mul_true (B : SimplicialFan V) (c : V → ℝ) :
    (B.p1Bundle c).rayClass (Sum.inr false) * (B.p1Bundle c).rayClass (Sum.inr true) = 0 := by
  have hnot : ({Sum.inr false, Sum.inr true} : Finset (V ⊕ Bool)) ∉ (B.p1Bundle c).cones := by
    rw [mem_p1Bundle_cones_iff, mem_projLineFan_cones_iff]
    intro h
    have hR : rightPart ({Sum.inr false, Sum.inr true} : Finset (V ⊕ Bool)) = {false, true} := by
      ext b; simp
    rw [hR] at h
    rcases h.2 with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  have h0 := (B.p1Bundle c).coneMonomial_eq_zero_of_notMem hnot
  rw [coneMonomial_def, Finset.prod_pair (by intro h; cases h)] at h0
  exact h0

lemma p1Bundle_rayClass_inr_false_eq (B : SimplicialFan V) (c : V → ℝ) :
    (B.p1Bundle c).rayClass (Sum.inr false) =
      p1BundleZ B c + (1 / 2 : ℝ) • p1BundleBaseHom B c (p1BundleC1 B c) := by
  rw [← p1Bundle_fiber_linear_rel B c, p1BundleZ, smul_add, smul_sub]
  abel_nf
  rw [two_smul, ← add_smul]; norm_num

lemma p1Bundle_rayClass_inr_true_eq (B : SimplicialFan V) (c : V → ℝ) :
    (B.p1Bundle c).rayClass (Sum.inr true) =
      p1BundleZ B c - (1 / 2 : ℝ) • p1BundleBaseHom B c (p1BundleC1 B c) := by
  rw [← p1Bundle_fiber_linear_rel B c, p1BundleZ, smul_add, smul_sub]
  abel_nf
  rw [two_smul, ← add_smul]; norm_num

/-- Quadratic relation in `(B.p1Bundle c).ChowRing`: `z² = π^*((1/4) • γ²)`. -/
lemma p1BundleZ_sq (B : SimplicialFan V) (c : V → ℝ) :
    p1BundleZ B c * p1BundleZ B c = p1BundleBaseHom B c (p1BundleQ B c) := by
  have hmul := p1Bundle_rayClass_false_mul_true B c
  rw [p1Bundle_rayClass_inr_false_eq, p1Bundle_rayClass_inr_true_eq] at hmul
  rw [p1BundleQ, map_smul, map_pow, sq]
  have hq : ((1 / 2 : ℝ) • p1BundleBaseHom B c (p1BundleC1 B c)) *
      ((1 / 2 : ℝ) • p1BundleBaseHom B c (p1BundleC1 B c)) =
      (1 / 4 : ℝ) • (p1BundleBaseHom B c (p1BundleC1 B c) *
        p1BundleBaseHom B c (p1BundleC1 B c)) := by
    rw [smul_mul_smul_comm]; norm_num
  linear_combination hmul + hq

/-- Forward algebra homomorphism `(B.p1Bundle c).ChowRing →ₐ[ℝ] QuadExt B.ChowRing q`. -/
noncomputable def p1BundleToQuad (B : SimplicialFan V) (c : V → ℝ) :
    (B.p1Bundle c).ChowRing →ₐ[ℝ] QuadExt B.ChowRing (p1BundleQ B c) :=
  (B.p1Bundle c).liftChowHom
    (Sum.elim (fun v ↦ QuadExt.baseHom (p1BundleQ B c) (B.rayClass v))
      (fun b ↦ ⟨(if b then -(1 / 2 : ℝ) else 1 / 2) • p1BundleC1 B c, 1⟩))
    (fun τ hτ ↦ by
      rw [mem_p1Bundle_cones_iff] at hτ
      have hprod : ∏ x ∈ τ,
            Sum.elim (fun v ↦ QuadExt.baseHom (p1BundleQ B c) (B.rayClass v))
              (fun b ↦ ⟨(if b then -(1 / 2 : ℝ) else 1 / 2) • p1BundleC1 B c, 1⟩) x =
          (∏ v ∈ leftPart τ,
              QuadExt.baseHom (p1BundleQ B c) (B.rayClass v)) *
            (∏ b ∈ rightPart τ,
              (⟨(if b then -(1 / 2 : ℝ) else 1 / 2) • p1BundleC1 B c, 1⟩ :
                QuadExt B.ChowRing (p1BundleQ B c))) := by
        conv_lhs => rw [← union_map_leftPart_rightPart τ]
        rw [Finset.prod_union (disjoint_map_inl_inr _ _), Finset.prod_map, Finset.prod_map]
        rfl
      rw [hprod]
      by_cases hL : leftPart τ ∈ B.cones
      · have hR : rightPart τ ∉ projLineFan.cones := fun h ↦ hτ ⟨hL, h⟩
        have hReq : rightPart τ = {false, true} := by
          rw [mem_projLineFan_cones_iff] at hR
          have hsub : rightPart τ ⊆ ({false, true} : Finset Bool) := fun b _ ↦ by
            cases b <;> simp
          have hge : 2 ≤ (rightPart τ).card := by
            by_contra hlt
            push Not at hlt
            have hle : (rightPart τ).card ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
            · exact hR (Or.inl (Finset.card_eq_zero.mp h0))
            · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
              cases b
              · exact hR (Or.inr (Or.inl hb))
              · exact hR (Or.inr (Or.inr hb))
          exact Finset.eq_of_subset_of_card_le hsub (by
            have h2 : ({false, true} : Finset Bool).card = 2 := by decide
            omega)
        rw [hReq, Finset.prod_pair (by decide)]
        have hzero : (⟨(1 / 2 : ℝ) • p1BundleC1 B c, 1⟩ :
              QuadExt B.ChowRing (p1BundleQ B c)) *
            ⟨(-(1 / 2 : ℝ)) • p1BundleC1 B c, 1⟩ = 0 := by
          ext
          · rw [QuadExt.mul_fst, QuadExt.zero_fst]
            simp only [mul_one, p1BundleQ, sq, smul_mul_smul_comm]
            rw [← add_smul]; norm_num
          · simp only [QuadExt.mul_snd, QuadExt.zero_snd, mul_one, one_mul]
            rw [← add_smul]; norm_num
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hzero, mul_zero]
      · rw [← map_prod, ← coneMonomial_def, B.coneMonomial_eq_zero_of_notMem hL,
          map_zero, zero_mul])
    (fun f hf ↦ by
      rw [mem_p1Bundle_linForms_iff] at hf
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      have hlinB : ∑ v : V, (f (Sum.inl v) - f (Sum.inr true) * c v) • B.rayClass v = 0 :=
        B.sum_smul_rayClass_eq_zero hf.2
      have hsumL : ∑ v : V, f (Sum.inl v) • B.rayClass v =
          f (Sum.inr true) • p1BundleC1 B c := by
        have hsub : ∑ v : V, f (Sum.inl v) • B.rayClass v -
            f (Sum.inr true) • p1BundleC1 B c = 0 := by
          rw [p1BundleC1, Finset.smul_sum, ← Finset.sum_sub_distrib]
          simpa [sub_smul, mul_smul] using hlinB
        exact sub_eq_zero.mp hsub
      ext
      · simp only [QuadExt.add_fst, QuadExt.sum_fst, QuadExt.smul_fst, QuadExt.baseHom_fst,
          Sum.elim_inl, Sum.elim_inr, ↓reduceIte, Bool.false_eq_true, QuadExt.zero_fst,
          hsumL, smul_smul]
        rw [← add_smul, ← add_smul]
        have h0 : f (Sum.inr true) +
            (f (Sum.inr true) * -(1 / 2) + f (Sum.inr false) * (1 / 2)) = 0 := by
          linarith [hf.1]
        rw [h0, zero_smul]
      · simp only [QuadExt.add_snd, QuadExt.sum_snd, QuadExt.smul_snd, QuadExt.baseHom_snd,
          Sum.elim_inl, Sum.elim_inr, smul_zero, Finset.sum_const_zero, zero_add,
          QuadExt.zero_snd]
        rw [← add_smul]
        have h0 : f (Sum.inr true) + f (Sum.inr false) = 0 := by linarith [hf.1]
        rw [h0, zero_smul])

/-- Backward algebra homomorphism `QuadExt B.ChowRing q →ₐ[ℝ] (B.p1Bundle c).ChowRing`. -/
noncomputable def quadToP1Bundle (B : SimplicialFan V) (c : V → ℝ) :
    QuadExt B.ChowRing (p1BundleQ B c) →ₐ[ℝ] (B.p1Bundle c).ChowRing where
  toFun x := p1BundleBaseHom B c x.fst + p1BundleBaseHom B c x.snd * p1BundleZ B c
  map_one' := by simp
  map_mul' x y := by
    simp only [QuadExt.mul_fst, QuadExt.mul_snd, map_add, map_mul, ← p1BundleZ_sq B c]
    ring
  map_zero' := by simp
  map_add' x y := by simp only [QuadExt.add_fst, QuadExt.add_snd, map_add]; ring
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

/-- Algebra isomorphism `(B.p1Bundle c).ChowRing ≃ₐ[ℝ] QuadExt B.ChowRing (p1BundleQ B c)`. -/
noncomputable def p1BundleAlgEquiv (B : SimplicialFan V) (c : V → ℝ) :
    (B.p1Bundle c).ChowRing ≃ₐ[ℝ] QuadExt B.ChowRing (p1BundleQ B c) :=
  AlgEquiv.ofAlgHom (p1BundleToQuad B c) (quadToP1Bundle B c)
    (by
      have hcomp_base : (p1BundleToQuad B c).comp (p1BundleBaseHom B c) =
          QuadExt.baseHom (p1BundleQ B c) := by
        apply B.chowRing_algHom_ext
        intro v
        simp [p1BundleToQuad]
      have hz : p1BundleToQuad B c (p1BundleZ B c) = QuadExt.gen (p1BundleQ B c) := by
        rw [p1BundleZ, map_smul, map_add]
        simp only [p1BundleToQuad, liftChowHom_rayClass, Sum.elim_inr, Bool.false_eq_true,
          ↓reduceIte]
        ext
        · simp only [QuadExt.smul_fst, QuadExt.add_fst, QuadExt.gen_fst]
          rw [← add_smul]; norm_num
        · simp only [QuadExt.smul_snd, QuadExt.add_snd, QuadExt.gen_snd]
          rw [← two_smul ℝ, smul_smul]; norm_num
      have hrt : ∀ x : QuadExt B.ChowRing (p1BundleQ B c),
          p1BundleToQuad B c (quadToP1Bundle B c x) = x := by
        intro x
        simp only [quadToP1Bundle, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, map_add, map_mul, hz]
        have hb : ∀ a, p1BundleToQuad B c (p1BundleBaseHom B c a) =
            QuadExt.baseHom (p1BundleQ B c) a :=
          fun a ↦ AlgHom.congr_fun hcomp_base a
        rw [hb, hb]
        ext <;> simp
      exact AlgHom.ext hrt)
    (by
      apply (B.p1Bundle c).chowRing_algHom_ext
      intro x
      cases x with
      | inl v =>
        simp [p1BundleToQuad, quadToP1Bundle]
      | inr b =>
        cases b with
        | false =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, p1BundleToQuad, liftChowHom_rayClass,
            Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, quadToP1Bundle, AlgHom.coe_mk,
            RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_smul, map_one, one_mul]
          rw [p1Bundle_rayClass_inr_false_eq, add_comm]
        | true =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, p1BundleToQuad, liftChowHom_rayClass,
            Sum.elim_inr, ↓reduceIte, quadToP1Bundle, AlgHom.coe_mk, RingHom.coe_mk,
            MonoidHom.coe_mk, OneHom.coe_mk, neg_smul, map_neg, map_smul, map_one, one_mul]
          rw [p1Bundle_rayClass_inr_true_eq, sub_eq_add_neg, add_comm])

@[simp] lemma p1BundleAlgEquiv_rayClass_inl (B : SimplicialFan V) (c : V → ℝ) (v : V) :
    p1BundleAlgEquiv B c ((B.p1Bundle c).rayClass (Sum.inl v)) =
      QuadExt.baseHom (p1BundleQ B c) (B.rayClass v) := by
  change p1BundleToQuad B c ((B.p1Bundle c).rayClass (Sum.inl v)) = _
  simp [p1BundleToQuad]

@[simp] lemma p1BundleAlgEquiv_rayClass_inr_false (B : SimplicialFan V) (c : V → ℝ) :
    p1BundleAlgEquiv B c ((B.p1Bundle c).rayClass (Sum.inr false)) =
      ⟨(1 / 2 : ℝ) • p1BundleC1 B c, 1⟩ := by
  change p1BundleToQuad B c ((B.p1Bundle c).rayClass (Sum.inr false)) = _
  simp [p1BundleToQuad]

@[simp] lemma p1BundleAlgEquiv_rayClass_inr_true (B : SimplicialFan V) (c : V → ℝ) :
    p1BundleAlgEquiv B c ((B.p1Bundle c).rayClass (Sum.inr true)) =
      ⟨(-(1 / 2 : ℝ)) • p1BundleC1 B c, 1⟩ := by
  change p1BundleToQuad B c ((B.p1Bundle c).rayClass (Sum.inr true)) = _
  simp [p1BundleToQuad]

@[simp] lemma p1BundleAlgEquiv_baseHom (B : SimplicialFan V) (c : V → ℝ) (a : B.ChowRing) :
    p1BundleAlgEquiv B c (p1BundleBaseHom B c a) =
      QuadExt.baseHom (p1BundleQ B c) a := by
  have h : (p1BundleAlgEquiv B c).toAlgHom.comp (p1BundleBaseHom B c) =
      QuadExt.baseHom (p1BundleQ B c) := by
    apply B.chowRing_algHom_ext
    intro v; simp
  exact AlgHom.congr_fun h a

@[simp] lemma p1BundleAlgEquiv_p1BundleZ (B : SimplicialFan V) (c : V → ℝ) :
    p1BundleAlgEquiv B c (p1BundleZ B c) = QuadExt.gen (p1BundleQ B c) := by
  rw [p1BundleZ, map_smul, map_add, p1BundleAlgEquiv_rayClass_inr_false,
    p1BundleAlgEquiv_rayClass_inr_true]
  ext
  · simp only [QuadExt.smul_fst, QuadExt.add_fst, QuadExt.gen_fst]
    rw [← add_smul]; norm_num
  · simp only [QuadExt.smul_snd, QuadExt.add_snd, QuadExt.gen_snd]
    rw [← two_smul ℝ, smul_smul]; norm_num

@[simp] lemma p1BundleAlgEquiv_symm_apply (B : SimplicialFan V) (c : V → ℝ)
    (x : QuadExt B.ChowRing (p1BundleQ B c)) :
    (p1BundleAlgEquiv B c).symm x =
      p1BundleBaseHom B c x.fst + p1BundleBaseHom B c x.snd * p1BundleZ B c := rfl

lemma p1BundleAlgEquiv_mem_piece (B : SimplicialFan V) (c : V → ℝ) {k : ℕ}
    {x : (B.p1Bundle c).ChowRing} :
    x ∈ (B.p1Bundle c).piece k ↔
      p1BundleAlgEquiv B c x ∈ QuadExt.piece B.piece (p1BundleQ B c) k := by
  have hgm : SetLike.GradedMonoid (QuadExt.piece B.piece (p1BundleQ B c)) :=
    QuadExt.piece_gradedMonoid (p1BundleQ_mem_two B c)
  constructor
  · intro hx
    rw [(B.p1Bundle c).piece_eq_span_coneMonomial k] at hx
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by
        rw [map_add]; exact (QuadExt.piece B.piece (p1BundleQ B c) k).add_mem ih₁ ih₂)
      (fun r _ _ ih ↦ by
        rw [map_smul]; exact (QuadExt.piece B.piece (p1BundleQ B c) k).smul_mem r ih) hx
    obtain ⟨σ, _, hcard, rfl⟩ := hy
    have hgen : ∀ y : V ⊕ Bool,
        p1BundleAlgEquiv B c ((B.p1Bundle c).rayClass y) ∈
          QuadExt.piece B.piece (p1BundleQ B c) 1 := by
      intro y
      cases y with
      | inl v =>
        rw [p1BundleAlgEquiv_rayClass_inl]
        exact ⟨B.rayClass_mem_one v, (B.piece 0).zero_mem⟩
      | inr b =>
        cases b
        · rw [p1BundleAlgEquiv_rayClass_inr_false]
          exact ⟨(B.piece 1).smul_mem _ (p1BundleC1_mem_one B c),
            show (1 : B.ChowRing) ∈ B.piece 0 from SetLike.GradedOne.one_mem⟩
        · rw [p1BundleAlgEquiv_rayClass_inr_true]
          exact ⟨(B.piece 1).smul_mem _ (p1BundleC1_mem_one B c),
            show (1 : B.ChowRing) ∈ B.piece 0 from SetLike.GradedOne.one_mem⟩
    rw [coneMonomial_def, map_prod]
    suffices hprod : ∀ s : Finset (V ⊕ Bool),
        ∏ z ∈ s, p1BundleAlgEquiv B c ((B.p1Bundle c).rayClass z) ∈
          QuadExt.piece B.piece (p1BundleQ B c) s.card by
      rw [← hcard]; exact hprod σ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.card_empty]
      exact hgm.one_mem
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
      exact hgm.mul_mem (hgen a) ih
  · intro hx
    have hinv : (p1BundleAlgEquiv B c).symm (p1BundleAlgEquiv B c x) = x :=
      (p1BundleAlgEquiv B c).symm_apply_apply x
    rw [← hinv, p1BundleAlgEquiv_symm_apply]
    cases k with
    | zero =>
      rw [hx.2, map_zero, zero_mul, add_zero]
      exact p1BundleBaseHom_mem_piece B c hx.1
    | succ m =>
      have h1 : p1BundleBaseHom B c (p1BundleAlgEquiv B c x).fst ∈ (B.p1Bundle c).piece (m + 1) :=
        p1BundleBaseHom_mem_piece B c hx.1
      have h2 : p1BundleBaseHom B c (p1BundleAlgEquiv B c x).snd * p1BundleZ B c ∈
          (B.p1Bundle c).piece (m + 1) :=
        SetLike.GradedMul.mul_mem
          (p1BundleBaseHom_mem_piece B c hx.2) (p1BundleZ_mem_one B c)
      exact ((B.p1Bundle c).piece (m + 1)).add_mem h1 h2

/-- Graded linear equivalence on degree-`k` pieces induced by `p1BundleAlgEquiv`. -/
noncomputable def p1BundlePieceEquiv (B : SimplicialFan V) (c : V → ℝ) (k : ℕ) :
    (B.p1Bundle c).piece k ≃ₗ[ℝ] QuadExt.piece B.piece (p1BundleQ B c) k where
  toFun x := ⟨p1BundleAlgEquiv B c x.1, (p1BundleAlgEquiv_mem_piece B c).mp x.2⟩
  invFun y := ⟨(p1BundleAlgEquiv B c).symm y.1,
    (p1BundleAlgEquiv_mem_piece B c).mpr
      (by rw [(p1BundleAlgEquiv B c).apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext ((p1BundleAlgEquiv B c).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((p1BundleAlgEquiv B c).apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add (p1BundleAlgEquiv B c) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (p1BundleAlgEquiv B c) r x.1)

/-- Top-degree pushforward formula on a `ℙ¹`-bundle: `deg_{ℙ¹(B)}(a + b z) = deg_B(b)`. -/
theorem balancedDeg_p1Bundle (B : SimplicialFan V) (c : V → ℝ) (hB : B.IsBalanced)
    (x : (B.p1Bundle c).piece (B.p1Bundle c).dim) :
    (B.p1Bundle c).balancedDeg (hB.p1Bundle c) x =
      B.balancedDeg hB ⟨(p1BundleAlgEquiv B c x.1).snd,
        ((p1BundleAlgEquiv_mem_piece B c).mp x.2).2⟩ := by
  let φ : (B.p1Bundle c).piece (B.p1Bundle c).dim →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ B.balancedDeg hB ⟨(p1BundleAlgEquiv B c y.1).snd,
        ((p1BundleAlgEquiv_mem_piece B c).mp y.2).2⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext
        change (p1BundleAlgEquiv B c (y₁.1 + y₂.1)).snd = _
        rw [map_add]; rfl
      map_smul' := fun r y ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
        change (p1BundleAlgEquiv B c (r • y.1)).snd = _
        rw [map_smul]; rfl }
  have hφ : φ = (B.p1Bundle c).balancedDeg (hB.p1Bundle c) := by
    refine (B.p1Bundle c).balancedDeg_eq_of_coneMonomial (hB.p1Bundle c) φ fun σ hσ hc ↦ ?_
    rw [mem_p1Bundle_cones_iff] at hσ
    have hleL := B.card_le_dim hσ.1
    have hleR := projLineFan.card_le_dim hσ.2
    rw [projLineFan_dim] at hleR
    have hsum : (leftPart σ).card + (rightPart σ).card = B.dim + 1 := by
      rw [← card_eq_card_leftPart_add_card_rightPart]; exact hc
    have hcL : (leftPart σ).card = B.dim := by omega
    have hcR : (rightPart σ).card = 1 := by omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcR
    have hσ_eq : σ = (leftPart σ).map inlEmb ∪ {Sum.inr b} := by
      rw [← union_map_leftPart_rightPart σ, hb]; simp
    have hdisj : Disjoint ((leftPart σ).map (inlEmb (V₂ := Bool))) {Sum.inr b} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_map]
      rintro ⟨v, _, hEq⟩; exact Sum.inl_ne_inr hEq
    have hmon : (B.p1Bundle c).coneMonomial σ =
        p1BundleBaseHom B c (B.coneMonomial (leftPart σ)) *
          (B.p1Bundle c).rayClass (Sum.inr b) := by
      conv_lhs => rw [hσ_eq]
      rw [coneMonomial_union _ hdisj, p1BundleBaseHom_coneMonomial]
      congr 1
      rw [coneMonomial_def, Finset.prod_singleton]
    have hsnd : (p1BundleAlgEquiv B c ((B.p1Bundle c).coneMonomial σ)).snd =
        B.coneMonomial (leftPart σ) := by
      rw [hmon, map_mul, p1BundleAlgEquiv_baseHom]
      cases b
      · rw [p1BundleAlgEquiv_rayClass_inr_false]; simp
      · rw [p1BundleAlgEquiv_rayClass_inr_true]; simp
    have hc' : σ.card = B.dim + 1 := hc
    have hmem_snd : (p1BundleAlgEquiv B c ((B.p1Bundle c).coneMonomial σ)).snd ∈ B.piece B.dim :=
      (QuadExt.mem_piece_succ.mp
        ((p1BundleAlgEquiv_mem_piece B c).mp
          (hc' ▸ (B.p1Bundle c).coneMonomial_mem_piece σ))).2
    have hsub : (⟨(p1BundleAlgEquiv B c ((B.p1Bundle c).coneMonomial σ)).snd, hmem_snd⟩ :
        B.piece B.dim) =
        ⟨B.coneMonomial (leftPart σ), hcL ▸ B.coneMonomial_mem_piece (leftPart σ)⟩ :=
      Subtype.ext hsnd
    change B.balancedDeg hB _ = 1
    rw [hsub]
    exact B.balancedDeg_coneMonomial hB hσ.1 hcL
  exact (congrArg
    (fun f : (B.p1Bundle c).piece (B.p1Bundle c).dim →ₗ[ℝ] ℝ ↦ f x) hφ).symm

/-! ### 4. Trivialization, Star Classifications, and Ample Classes -/

/-- When the twist `c = 0`, `B.p1Bundle 0` is isomorphic to the product fan `B.prod projLineFan`. -/
def p1BundleZeroIso (B : SimplicialFan V) : FanIso (B.p1Bundle 0) (B.prod projLineFan) where
  toEquiv := Equiv.refl (V ⊕ Bool)
  dim_eq := rfl
  cones_iff σ := by
    have hmap : σ.map (Equiv.refl (V ⊕ Bool)).toEmbedding = σ := by ext x; simp
    rw [hmap, mem_p1Bundle_cones_iff, mem_prod_cones_iff]
  linForms_iff f := by
    rw [mem_p1Bundle_linForms_iff, mem_prod_linForms_iff, mem_projLineFan_linForms_iff, and_comm]
    simp [Function.comp_def]

/-- The star of `B.p1Bundle c` at a fiber ray `Sum.inr b` is canonically isomorphic to `B`. -/
def p1StarInrIso (B : SimplicialFan V) (c : V → ℝ) (b : Bool) :
    FanIso ((B.p1Bundle c).star (Sum.inr b)) B := by
  have hmem : ∀ v : V, Sum.inl v ≠ Sum.inr b ∧
      ({Sum.inr b, Sum.inl v} : Finset (V ⊕ Bool)) ∈ (B.p1Bundle c).cones := by
    intro v
    refine ⟨Sum.inl_ne_inr, ?_⟩
    rw [mem_p1Bundle_cones_iff]
    have hL : leftPart ({Sum.inr b, Sum.inl v} : Finset (V ⊕ Bool)) = {v} := by ext x; simp
    have hR : rightPart ({Sum.inr b, Sum.inl v} : Finset (V ⊕ Bool)) = {b} := by ext y; simp
    rw [hL, hR]
    exact ⟨B.singleton_mem v, projLineFan.singleton_mem b⟩
  let eqv : (B.p1Bundle c).StarVert (Sum.inr b) ≃ V :=
    { toFun := fun w ↦
        match hw : w.1 with
        | Sum.inl v => v
        | Sum.inr b' =>
          False.elim <| by
            have hne : b' ≠ b := fun h ↦ w.2.1 (by rw [hw, h])
            have h2 := w.2.2
            rw [hw, mem_p1Bundle_cones_iff] at h2
            have hR : rightPart ({Sum.inr b, Sum.inr b'} : Finset (V ⊕ Bool)) = {b, b'} := by
              ext y; simp
            rw [hR] at h2
            have hcard := projLineFan.card_le_dim h2.2
            rw [Finset.card_pair hne.symm, projLineFan_dim] at hcard; omega
      invFun := fun v ↦ ⟨Sum.inl v, hmem v⟩
      left_inv := fun w ↦ by
        rcases w with ⟨v | b', hw⟩
        · rfl
        · exfalso
          have hne : b' ≠ b := fun h ↦ hw.1 (by rw [h])
          have h2 := hw.2
          rw [mem_p1Bundle_cones_iff] at h2
          have hR : rightPart ({Sum.inr b, Sum.inr b'} : Finset (V ⊕ Bool)) = {b, b'} := by
            ext y; simp
          rw [hR] at h2
          have hcard := projLineFan.card_le_dim h2.2
          rw [Finset.card_pair hne.symm, projLineFan_dim] at hcard; omega
      right_inv := fun v ↦ by simp }
  exact
    { toEquiv := eqv
      dim_eq := by simp
      cones_iff := fun σ ↦ by
        rw [mem_star_cones_iff, mem_p1Bundle_cones_iff, leftPart_insert_inr, rightPart_insert_inr]
        have hL : leftPart ((B.p1Bundle c).starLift (Sum.inr b) σ) =
            σ.map eqv.toEmbedding := by
          ext v
          simp only [mem_leftPart, mem_starLift_iff, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, hwσ, hwEq⟩
            refine ⟨w, hwσ, ?_⟩
            have h1 : eqv.symm v = w := Subtype.ext hwEq.symm
            rw [← h1, eqv.apply_symm_apply]
          · rintro ⟨w, hwσ, hEq⟩
            refine ⟨w, hwσ, ?_⟩
            have h1 := congrArg eqv.symm hEq
            rw [eqv.symm_apply_apply] at h1
            exact congrArg Subtype.val h1
        have hR : rightPart ((B.p1Bundle c).starLift (Sum.inr b) σ) = ∅ := by
          ext b'
          simp only [mem_rightPart, mem_starLift_iff, Finset.notMem_empty, iff_false, not_exists,
            not_and]
          intro w _ hwEq
          have h1 : w = eqv.symm (eqv w) := (eqv.symm_apply_apply w).symm
          have h2 : w.1 = Sum.inl (eqv w) := congrArg Subtype.val h1
          exact Sum.inl_ne_inr (h2.symm.trans hwEq)
        rw [hL, hR]
        exact and_iff_left (projLineFan.singleton_mem b)
      linForms_iff := fun g ↦ by
        refine Iff.symm ?_
        rw [mem_star_linForms_iff]
        constructor
        · rintro ⟨f, hf, hfb, hfg⟩
          rw [mem_p1Bundle_linForms_iff] at hf
          have hft : f (Sum.inr true) = 0 := by cases b <;> linarith [hf.1, hfb]
          have hgEq : g = fun v ↦ f (Sum.inl v) - f (Sum.inr true) * c v := by
            ext v
            have h1 := hfg (eqv.symm v)
            rw [Function.comp_apply, eqv.apply_symm_apply] at h1
            simpa [eqv, hft] using h1
          rw [hgEq]; exact hf.2
        · intro hg
          refine ⟨Sum.elim g 0, ?_, rfl, fun w ↦ ?_⟩
          · rw [mem_p1Bundle_linForms_iff]
            exact ⟨by simp, by simpa using hg⟩
          · have h1 : w.1 = Sum.inl (eqv w) :=
              congrArg Subtype.val (eqv.symm_apply_apply w).symm
            rw [h1]; rfl }

@[simp] lemma p1StarInrIso_starPull_baseHom (B : SimplicialFan V) (c : V → ℝ) (b : Bool)
    (a : B.ChowRing) :
    (p1StarInrIso B c b).chowEquiv
      ((B.p1Bundle c).starPull (Sum.inr b) (p1BundleBaseHom B c a)) = a := by
  have h : ((p1StarInrIso B c b).chowEquiv.toAlgHom.comp
      ((B.p1Bundle c).starPull (Sum.inr b))).comp (p1BundleBaseHom B c) =
      AlgHom.id ℝ B.ChowRing := by
    apply B.chowRing_algHom_ext
    intro v
    have hv : ((p1StarInrIso B c b).toEquiv.symm v).1 = Sum.inl v := rfl
    simp only [AlgHom.comp_apply, AlgHom.id_apply, p1BundleBaseHom_rayClass, ← hv,
      (B.p1Bundle c).starPull_rayClass_of_mem]
    exact ((p1StarInrIso B c b).chowEquiv_rayClass _).trans (by rw [Equiv.apply_symm_apply])
  exact AlgHom.congr_fun h a

/-- The star of `B.p1Bundle c` at a base ray `Sum.inl v` is isomorphic to a `ℙ¹`-bundle over
`B.star v` with an adjusted twist `c' : B.StarVert v → ℝ`. -/
lemma exists_p1StarInlIso (B : SimplicialFan V) (c : V → ℝ) (v : V) :
    ∃ c' : B.StarVert v → ℝ,
      Nonempty (FanIso ((B.p1Bundle c).star (Sum.inl v)) ((B.star v).p1Bundle c')) := by
  obtain ⟨hv_form, hv_mem, hv_one⟩ := B.simplicial (B.singleton_mem v) (fun _ ↦ 1)
  have hhv : hv_form v = 1 := hv_one v (Finset.mem_singleton_self v)
  let c' : B.StarVert v → ℝ := fun u ↦ c u.1 - c v * hv_form u.1
  refine ⟨c', ⟨?_⟩⟩
  have hmemInl : ∀ u : B.StarVert v,
      (Sum.inl u.1 : V ⊕ Bool) ≠ Sum.inl v ∧
        ({Sum.inl v, Sum.inl u.1} : Finset (V ⊕ Bool)) ∈ (B.p1Bundle c).cones := by
    intro u
    refine ⟨fun h ↦ u.2.1 (Sum.inl.inj h), ?_⟩
    rw [mem_p1Bundle_cones_iff]
    have hL : leftPart ({Sum.inl v, Sum.inl u.1} : Finset (V ⊕ Bool)) = {v, u.1} := by
      ext x; simp
    have hR : rightPart ({Sum.inl v, Sum.inl u.1} : Finset (V ⊕ Bool)) = ∅ := by
      ext y; simp
    rw [hL, hR]; exact ⟨u.2.2, projLineFan.empty_mem⟩
  have hmemInr : ∀ b : Bool,
      (Sum.inr b : V ⊕ Bool) ≠ Sum.inl v ∧
        ({Sum.inl v, Sum.inr b} : Finset (V ⊕ Bool)) ∈ (B.p1Bundle c).cones := by
    intro b
    refine ⟨Sum.inr_ne_inl, ?_⟩
    rw [mem_p1Bundle_cones_iff]
    have hL : leftPart ({Sum.inl v, Sum.inr b} : Finset (V ⊕ Bool)) = {v} := by ext x; simp
    have hR : rightPart ({Sum.inl v, Sum.inr b} : Finset (V ⊕ Bool)) = {b} := by ext y; simp
    rw [hL, hR]; exact ⟨B.singleton_mem v, projLineFan.singleton_mem b⟩
  let eqv : (B.p1Bundle c).StarVert (Sum.inl v) ≃ B.StarVert v ⊕ Bool :=
    { toFun := fun w ↦
        match hw : w.1 with
        | Sum.inl x => Sum.inl ⟨x, fun hx ↦ w.2.1 (by rw [hw, hx]), by
            have h2 := w.2.2
            rw [hw, mem_p1Bundle_cones_iff] at h2
            have hL : leftPart ({Sum.inl v, Sum.inl x} : Finset (V ⊕ Bool)) = {v, x} := by
              ext y; simp
            rw [hL] at h2; exact h2.1⟩
        | Sum.inr b => Sum.inr b
      invFun := fun s ↦
        match s with
        | Sum.inl u => ⟨Sum.inl u.1, hmemInl u⟩
        | Sum.inr b => ⟨Sum.inr b, hmemInr b⟩
      left_inv := fun w ↦ by
        rcases w with ⟨x | b, hw⟩ <;> rfl
      right_inv := fun s ↦ by cases s <;> simp }
  have hdim : 1 ≤ B.dim := by
    have := B.card_le_dim (B.singleton_mem v); simpa using this
  exact
    { toEquiv := eqv
      dim_eq := by simp; omega
      cones_iff := fun σ ↦ by
        rw [mem_star_cones_iff, mem_p1Bundle_cones_iff, mem_p1Bundle_cones_iff,
          mem_star_cones_iff, leftPart_insert_inl, rightPart_insert_inl]
        have hL : leftPart ((B.p1Bundle c).starLift (Sum.inl v) σ) =
            B.starLift v (leftPart (σ.map eqv.toEmbedding)) := by
          ext x
          simp only [mem_leftPart, mem_starLift_iff, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, hwσ, hwEq⟩
            have hxw : eqv w = Sum.inl ⟨x, fun hx ↦ w.2.1 (by rw [hwEq, hx]), by
              have h2 := w.2.2
              rw [hwEq, mem_p1Bundle_cones_iff] at h2
              have hL2 : leftPart ({Sum.inl v, Sum.inl x} : Finset (V ⊕ Bool)) = {v, x} := by
                ext y; simp
              rw [hL2] at h2; exact h2.1⟩ := by
              dsimp [eqv]; split
              next y hy =>
                have hxy : y = x := Sum.inl.inj (hy.symm.trans hwEq)
                subst hxy; rfl
              next y hy => exact absurd (hy.symm.trans hwEq) Sum.inr_ne_inl
            exact ⟨_, ⟨w, hwσ, hxw⟩, rfl⟩
          · rintro ⟨u, ⟨w, hwσ, hwu⟩, rfl⟩
            refine ⟨w, hwσ, ?_⟩
            have hinv := congrArg eqv.symm hwu
            rw [eqv.symm_apply_apply] at hinv
            exact congrArg Subtype.val hinv
        have hR : rightPart ((B.p1Bundle c).starLift (Sum.inl v) σ) =
            rightPart (σ.map eqv.toEmbedding) := by
          ext b
          simp only [mem_rightPart, mem_starLift_iff, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨w, hwσ, hwEq⟩
            refine ⟨w, hwσ, ?_⟩
            dsimp [eqv]; split
            next x hx => exact absurd (hx.symm.trans hwEq) Sum.inl_ne_inr
            next b' hb' => rw [Sum.inr.inj (hb'.symm.trans hwEq)]
          · rintro ⟨w, hwσ, hwb⟩
            refine ⟨w, hwσ, ?_⟩
            have hinv := congrArg eqv.symm hwb
            rw [eqv.symm_apply_apply] at hinv
            exact congrArg Subtype.val hinv
        rw [hL, hR]
      linForms_iff := fun f' ↦ by
        refine Iff.symm ?_
        rw [mem_star_linForms_iff, mem_p1Bundle_linForms_iff]
        constructor
        · rintro ⟨f, hf, hfv, hff'⟩
          rw [mem_p1Bundle_linForms_iff] at hf
          have hfr : ∀ b : Bool, f' (Sum.inr b) = f (Sum.inr b) := fun b ↦ by
            have h1 := hff' (eqv.symm (Sum.inr b))
            rw [Function.comp_apply, eqv.apply_symm_apply] at h1
            exact h1
          have hfl : ∀ u : B.StarVert v, f' (Sum.inl u) = f (Sum.inl u.1) := fun u ↦ by
            have h1 := hff' (eqv.symm (Sum.inl u))
            rw [Function.comp_apply, eqv.apply_symm_apply] at h1
            exact h1
          refine ⟨by rw [hfr, hfr]; exact hf.1, ?_⟩
          rw [mem_star_linForms_iff]
          let a : ℝ := f (Sum.inr true)
          let g' : V → ℝ :=
            (fun x ↦ f (Sum.inl x) - a * c x) + (a * c v) • hv_form
          refine ⟨g', B.linForms.add_mem hf.2 (B.linForms.smul_mem _ hv_mem), ?_, fun u ↦ ?_⟩
          · simp only [g', Pi.add_apply, Pi.smul_apply, smul_eq_mul, hhv, hfv]
            ring
          · simp only [g', c', a, hfl, hfr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        · rintro ⟨hfr, hfl⟩
          rw [mem_star_linForms_iff] at hfl
          obtain ⟨g', hg'_mem, hg'v, hg'_eq⟩ := hfl
          let a : ℝ := f' (Sum.inr true)
          let g : V → ℝ := g' - (a * c v) • hv_form
          let f : V ⊕ Bool → ℝ :=
            Sum.elim (fun x ↦ g x + a * c x) (fun b ↦ if b then a else -a)
          refine ⟨f, ?_, ?_, fun w ↦ ?_⟩
          · rw [mem_p1Bundle_linForms_iff]
            refine ⟨by simp [f], ?_⟩
            have hEq : (fun x ↦ f (Sum.inl x) - f (Sum.inr true) * c x) = g := by
              ext x; simp [f]
            rw [hEq]
            exact B.linForms.sub_mem hg'_mem (B.linForms.smul_mem _ hv_mem)
          · simp only [f, g, Sum.elim_inl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg'v, hhv]
            ring
          · cases hw : w.1 with
            | inl x =>
              have hEq : eqv w = Sum.inl ⟨x, fun hx ↦ w.2.1 (by rw [hw, hx]), by
                have h2 := w.2.2
                rw [hw, mem_p1Bundle_cones_iff] at h2
                have hL2 : leftPart ({Sum.inl v, Sum.inl x} : Finset (V ⊕ Bool)) = {v, x} := by
                  ext y; simp
                rw [hL2] at h2; exact h2.1⟩ := by
                dsimp [eqv]; split
                next y hy =>
                  have hxy : y = x := Sum.inl.inj (hy.symm.trans hw)
                  subst hxy; rfl
                next y hy => exact absurd (hy.symm.trans hw) Sum.inr_ne_inl
              rw [Function.comp_apply, hEq]
              have hgu := hg'_eq ⟨x, fun hx ↦ w.2.1 (by rw [hw, hx]), by
                have h2 := w.2.2
                rw [hw, mem_p1Bundle_cones_iff] at h2
                have hL2 : leftPart ({Sum.inl v, Sum.inl x} : Finset (V ⊕ Bool)) = {v, x} := by
                  ext y; simp
                rw [hL2] at h2; exact h2.1⟩
              simp only [f, g, a, Sum.elim_inl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              linarith
            | inr b =>
              have hEq : eqv w = Sum.inr b := by
                dsimp [eqv]; split
                next x hx => exact absurd (hx.symm.trans hw) Sum.inl_ne_inr
                next b' hb' => rw [Sum.inr.inj (hb'.symm.trans hw)]
              rw [Function.comp_apply, hEq]
              cases b
              · simp only [f, a, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]; linarith
              · simp only [f, a, Sum.elim_inr, ↓reduceIte] }

/-- Existence of ample classes on a `ℙ¹`-bundle: if `h` is ample on `B`, then `π^*(h) + s • z`
is ample on `B.p1Bundle c` for all sufficiently small `s > 0`. -/
lemma IsAmple.p1Bundle_add_smul {B : SimplicialFan V} {h : B.piece 1}
    (hB : B.IsAmple h) (c : V → ℝ) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ →
      (B.p1Bundle c).IsAmple ⟨p1BundleBaseHom B c h.1 + s • p1BundleZ B c,
        ((B.p1Bundle c).piece 1).add_mem
          (p1BundleBaseHom_mem_piece B c h.2)
          (((B.p1Bundle c).piece 1).smul_mem s (p1BundleZ_mem_one B c))⟩ := by
  have hbound : ∀ τ : Finset (V ⊕ Bool), τ ∈ (B.p1Bundle c).cones →
      ∃ s_τ : ℝ, 0 < s_τ ∧ ∀ s : ℝ, 0 < s → s < s_τ →
        ∃ w : V ⊕ Bool → ℝ,
          p1BundleBaseHom B c h.1 + s • p1BundleZ B c =
            ∑ x : V ⊕ Bool, w x • (B.p1Bundle c).rayClass x ∧
          (∀ x ∈ τ, w x = 0) ∧
          (∀ x : V ⊕ Bool, x ∉ τ → insert x τ ∈ (B.p1Bundle c).cones → 0 < w x) := by
    intro τ hτ
    rw [mem_p1Bundle_cones_iff] at hτ
    obtain ⟨a, ha_eq, ha_zero, ha_pos⟩ := hB (leftPart τ) hτ.1
    have hbase_eq : p1BundleBaseHom B c h.1 =
        ∑ v : V, a v • (B.p1Bundle c).rayClass (Sum.inl v) := by
      rw [ha_eq, map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, p1BundleBaseHom_rayClass]
    have hleR := projLineFan.card_le_dim hτ.2
    rw [projLineFan_dim] at hleR
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hleR with hc0 | hc1
    · have hRempty : rightPart τ = ∅ := Finset.card_eq_zero.mp hc0
      refine ⟨1, one_pos, fun s hs _ ↦ ⟨Sum.elim a (fun _ ↦ s / 2), ?_, ?_, ?_⟩⟩
      · rw [Fintype.sum_sum_type, Fintype.sum_bool, hbase_eq, p1BundleZ, smul_smul, smul_add]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hs2 : s * (1 / 2 : ℝ) = s / 2 := by ring
        rw [hs2, add_comm ((s / 2) • (B.p1Bundle c).rayClass (Sum.inr true))]
      · intro x hx
        cases x with
        | inl v => exact ha_zero v (mem_leftPart.mpr hx)
        | inr b =>
          have hb := mem_rightPart.mpr hx
          rw [hRempty] at hb; exact absurd hb (Finset.notMem_empty _)
      · intro x hx hi
        cases x with
        | inl v =>
          rw [mem_p1Bundle_cones_iff, leftPart_insert_inl] at hi
          exact ha_pos v (fun hv ↦ hx (mem_leftPart.mp hv)) hi.1
        | inr b =>
          simp only [Sum.elim_inr]; linarith
    · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨g, hg_mem, hg_eq⟩ := B.simplicial hτ.1 c
      let d : V → ℝ := fun v ↦ c v - g v
      have hc1_eq : p1BundleC1 B c = ∑ v : V, d v • B.rayClass v := by
        have h0 := B.sum_smul_rayClass_eq_zero hg_mem
        rw [p1BundleC1, ← sub_zero (∑ v : V, c v • B.rayClass v), ← h0,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [← sub_smul]
      let sgn : ℝ := if b then -1 else 1
      have hz_eq : p1BundleZ B c = (B.p1Bundle c).rayClass (Sum.inr (!b)) +
          (sgn / 2) • ∑ v : V, d v • (B.p1Bundle c).rayClass (Sum.inl v) := by
        have hbase_d : p1BundleBaseHom B c (p1BundleC1 B c) =
            ∑ v : V, d v • (B.p1Bundle c).rayClass (Sum.inl v) := by
          rw [hc1_eq, map_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, p1BundleBaseHom_rayClass]
        cases b
        · simp only [sgn, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          have h1 := p1Bundle_rayClass_inr_true_eq B c
          rw [hbase_d] at h1
          exact eq_add_of_sub_eq h1.symm
        · simp only [sgn, ↓reduceIte, Bool.not_true]
          have h1 := p1Bundle_rayClass_inr_false_eq B c
          rw [hbase_d] at h1
          have hneg : (-1 : ℝ) / 2 = -(1 / 2) := by ring
          rw [hneg, neg_smul]
          exact eq_add_of_sub_eq (by linear_combination -h1)
      let extV : Finset V := Finset.univ.filter fun v ↦
        v ∉ leftPart τ ∧ insert v (leftPart τ) ∈ B.cones
      let ratios : Finset ℝ := insert 1 (extV.image fun v ↦ a v / (|d v| + 1))
      have hratios_ne : ratios.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
      let s_τ : ℝ := ratios.min' hratios_ne
      have hs_pos : 0 < s_τ := by
        rw [Finset.lt_min'_iff]
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact one_pos
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr'
          obtain ⟨hv1, hv2⟩ := (Finset.mem_filter.mp hv).2
          have ha_v : 0 < a v := ha_pos v hv1 hv2
          have hden : 0 < |d v| + 1 := by positivity
          exact div_pos ha_v hden
      refine ⟨s_τ, hs_pos, fun s hs hlt ↦
        ⟨Sum.elim (fun v ↦ a v + s * (sgn / 2) * d v) (fun b' ↦ if b' = !b then s else 0),
          ?_, ?_, ?_⟩⟩
      · rw [hbase_eq, hz_eq, smul_add, smul_smul, Finset.smul_sum,
          add_comm (s • (B.p1Bundle c).rayClass (Sum.inr !b)), ← add_assoc,
          ← Finset.sum_add_distrib, Fintype.sum_sum_type, Fintype.sum_bool]
        congr 1
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [Sum.elim_inl, smul_smul, ← add_smul]
        · cases b <;> simp [Sum.elim_inr]
      · intro x hx
        cases x with
        | inl v =>
          have hv : v ∈ leftPart τ := mem_leftPart.mpr hx
          have hdv : d v = 0 := sub_eq_zero.mpr (hg_eq v hv).symm
          simp [ha_zero v hv, hdv]
        | inr b' =>
          have hb' : b' = b := by
            have := mem_rightPart.mpr hx
            rw [hb] at this; exact Finset.mem_singleton.mp this
          subst hb'
          simp
      · intro x hx hi
        cases x with
        | inl v =>
          rw [mem_p1Bundle_cones_iff, leftPart_insert_inl] at hi
          have hv_mem : v ∈ extV :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun h ↦ hx (mem_leftPart.mp h), hi.1⟩
          have hle_s : s_τ ≤ a v / (|d v| + 1) :=
            Finset.min'_le ratios _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv_mem))
          have hs_lt : s < a v / (|d v| + 1) := lt_of_lt_of_le hlt hle_s
          have hden : 0 < |d v| + 1 := by positivity
          have hs_mul : s * (|d v| + 1) < a v := (lt_div_iff₀ hden).mp hs_lt
          have habs : |s * (sgn / 2) * d v| ≤ s * |d v| := by
            rw [abs_mul, abs_mul, abs_of_pos hs]
            have hsgn : |sgn / 2| = 1 / 2 := by
              cases b <;> simp [sgn]; norm_num
            rw [hsgn]
            have : (1 / 2 : ℝ) ≤ 1 := by norm_num
            have h1 : s * (1 / 2) * |d v| ≤ s * 1 * |d v| := by nlinarith [abs_nonneg (d v)]
            linarith
          have hneg : -(s * |d v|) ≤ s * (sgn / 2) * d v := by
            have := neg_abs_le (s * (sgn / 2) * d v)
            linarith
          simp only [Sum.elim_inl]
          nlinarith
        | inr b' =>
          rw [mem_p1Bundle_cones_iff, rightPart_insert_inr] at hi
          have hb' : b' ∉ rightPart τ := fun h ↦ hx (mem_rightPart.mp h)
          have hgt := projLineFan.card_le_dim hi.2
          rw [Finset.card_insert_of_notMem hb', hc1, projLineFan_dim] at hgt; omega
  choose sfn hsfn_pos hsfn_rep using hbound
  let allS : Finset ℝ := insert 1 ((B.p1Bundle c).cones.attach.image fun τ ↦ sfn τ.1 τ.2)
  have hallS_ne : allS.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨allS.min' hallS_ne, ?_, fun s hs hlt τ hτ ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact one_pos
    · obtain ⟨⟨τ, hτ⟩, _, rfl⟩ := Finset.mem_image.mp hr'
      exact hsfn_pos τ hτ
  · have hle : allS.min' hallS_ne ≤ sfn τ hτ :=
      Finset.min'_le allS _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨τ, hτ⟩, Finset.mem_attach _ _, rfl⟩))
    exact hsfn_rep τ hτ s hs (lt_of_lt_of_le hlt hle)

end P1Bundle

end SimplicialFan
