module

public import PaperLib.Topology.Digital.Continuity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Digital Simplicial Cohomology and Cup Product

Reusable foundations for normalized digital simplicial cohomology on linearly ordered digital
images `(Y, κ)` with coefficients in a commutative ring `F`: ordered digital `q`-simplices,
degeneracy and simplicial face maps, Alexander–Whitney front and back faces, normalized digital
cochains, the simplicial coboundary operator `δ` with `δ² = 0`, digital cocycles, coboundaries,
and cohomology groups `H^q_κ(Y; F)`, the bilinear cup product satisfying the graded Leibniz rule,
and contravariant functoriality along digitally continuous monotone maps.

All theorems in this module are proved under standard Lean axioms.

## Main declarations

- **Ordered digital simplices & faces**: `OrderedDigitalSimplex`,
  `OrderedDigitalSimplex.isDegenerate`, `OrderedDigitalSimplex.face`,
  `OrderedDigitalSimplex.frontFace`, `OrderedDigitalSimplex.backFace`,
  `OrderedDigitalSimplex.vertex`, `OrderedDigitalSimplex.map`.
- **Normalized digital cochains**: `DigitalCochain`, `DigitalCochain.map_of_isDegenerate`.
- **Coboundary & cohomology**: `digitalCoboundary`, `digitalCoboundary_comp_eq_zero`,
  `DigitalCocycle`, `DigitalCoboundary`, `digitalCoboundary_le_digitalCocycle`,
  `DigitalCohomology`, `cohomologyMk`, `cohomologyMk_eq_zero_iff`.
- **Cup product & naturality**: `digitalCupProductCochain`, `digitalCoboundary_cup`,
  `digitalCupProduct`, `digitalCupProduct_mk`, `pullbackDigitalCochain`,
  `pullbackDigitalCochain_coboundary`, `pullbackDigitalCochain_cup`,
  `pullbackDigitalCohomology`, `pullbackDigitalCohomology_cup`,
  `pullbackDigitalCohomology_id`, `pullbackDigitalCohomology_comp`.
- **Base cohomology theorems**: `digitalCoboundary_zero_eq_zero_iff_const_on_connected`,
  `subsingleton_digitalCohomology_punit`, `digitalCohomology_cup_zero_left`,
  `digitalCohomology_cup_zero_right`.
-/

public section

namespace DigitalTopology

open scoped BigOperators
open SimpleGraph

universe u v w

/-! ### 1. Ordered Digital Simplices and Simplicial Face Maps -/

section OrderedSimplex

variable {Y : Type u} {Z : Type v} {κ : SimpleGraph Y} {μ : SimpleGraph Z}

/-- An ordered digital `q`-simplex in a linearly ordered digital image `(Y, κ)`: a monotone
`(q + 1)`-tuple of vertices whose entries are pairwise adjacent or equal in `κ`. -/
@[ext]
structure OrderedDigitalSimplex (κ : SimpleGraph Y) [LinearOrder Y] (q : ℕ) where
  /-- Ordered sequence of `q + 1` vertices in `Y`. -/
  val : Fin (q + 1) → Y
  /-- Monotonicity of the vertex sequence with respect to the linear order on `Y`. -/
  monotone : Monotone val
  /-- Pairwise digital adjacency or equality of all vertices in the simplex. -/
  adjOrEq : ∀ i j, κ.AdjOrEq (val i) (val j)

/-- An ordered digital `q`-simplex is degenerate if two consecutive vertices coincide. -/
@[expose]
def OrderedDigitalSimplex.isDegenerate [LinearOrder Y] {q : ℕ}
    (s : OrderedDigitalSimplex κ q) : Prop :=
  ∃ i : Fin q, s.val i.castSucc = s.val i.succ

theorem OrderedDigitalSimplex.isDegenerate_def [LinearOrder Y] {q : ℕ}
    (s : OrderedDigitalSimplex κ q) :
    s.isDegenerate = ∃ i : Fin q, s.val i.castSucc = s.val i.succ := rfl

theorem OrderedDigitalSimplex.isDegenerate_iff [LinearOrder Y] {q : ℕ}
    (s : OrderedDigitalSimplex κ q) :
    s.isDegenerate ↔ ∃ i : Fin q, s.val i.castSucc = s.val i.succ := Iff.rfl

/-- Every ordered digital `0`-simplex is non-degenerate. -/
theorem OrderedDigitalSimplex.not_isDegenerate_zero [LinearOrder Y]
    (s : OrderedDigitalSimplex κ 0) :
    ¬ s.isDegenerate := by
  rw [isDegenerate_iff]; rintro ⟨i, _⟩; exact i.elim0

/-- The `i`-th simplicial face `∂ᵢ s` obtained by omitting the `i`-th vertex. -/
@[expose]
def OrderedDigitalSimplex.face [LinearOrder Y] {q : ℕ} (i : Fin (q + 2))
    (s : OrderedDigitalSimplex κ (q + 1)) : OrderedDigitalSimplex κ q where
  val := s.val ∘ i.succAbove
  monotone := s.monotone.comp (Fin.strictMono_succAbove i).monotone
  adjOrEq a b := s.adjOrEq (i.succAbove a) (i.succAbove b)

@[simp, grind =]
theorem OrderedDigitalSimplex.face_val [LinearOrder Y] {q : ℕ} (i : Fin (q + 2))
    (s : OrderedDigitalSimplex κ (q + 1)) (j : Fin (q + 1)) :
    (s.face i).val j = s.val (i.succAbove j) := rfl

/-- The Alexander–Whitney front `p`-face restricting a `(p + q)`-simplex to indices `0, …, p`. -/
@[expose]
def OrderedDigitalSimplex.frontFace [LinearOrder Y] (p q : ℕ)
    (s : OrderedDigitalSimplex κ (p + q)) : OrderedDigitalSimplex κ p where
  val i := s.val ⟨i.1, by omega⟩
  monotone i j hij := s.monotone (Fin.mk_le_mk.mpr hij)
  adjOrEq i j := s.adjOrEq ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

@[simp, grind =]
theorem OrderedDigitalSimplex.frontFace_val [LinearOrder Y] (p q : ℕ)
    (s : OrderedDigitalSimplex κ (p + q)) (i : Fin (p + 1)) :
    (s.frontFace p q).val i = s.val ⟨i.1, by omega⟩ := rfl

/-- The Alexander–Whitney back `q`-face restricting a `(p + q)`-simplex to indices `p, …, p + q`. -/
@[expose]
def OrderedDigitalSimplex.backFace [LinearOrder Y] (p q : ℕ)
    (s : OrderedDigitalSimplex κ (p + q)) : OrderedDigitalSimplex κ q where
  val j := s.val ⟨p + j.1, by omega⟩
  monotone i j hij := s.monotone (Fin.mk_le_mk.mpr (Nat.add_le_add_left hij p))
  adjOrEq i j := s.adjOrEq ⟨p + i.1, by omega⟩ ⟨p + j.1, by omega⟩

@[simp, grind =]
theorem OrderedDigitalSimplex.backFace_val [LinearOrder Y] (p q : ℕ)
    (s : OrderedDigitalSimplex κ (p + q)) (j : Fin (q + 1)) :
    (s.backFace p q).val j = s.val ⟨p + j.1, by omega⟩ := rfl

/-- The constant ordered digital `0`-simplex concentrated at a single vertex `y : Y`. -/
@[expose]
def OrderedDigitalSimplex.vertex (κ : SimpleGraph Y) [LinearOrder Y] (y : Y) :
    OrderedDigitalSimplex κ 0 where
  val _ := y
  monotone _ _ _ := le_rfl
  adjOrEq _ _ := κ.adjOrEq_refl y

@[simp, grind =]
theorem OrderedDigitalSimplex.vertex_val [LinearOrder Y] (y : Y) (i : Fin 1) :
    (OrderedDigitalSimplex.vertex κ y).val i = y := rfl

/-- Pushforward of an ordered digital `q`-simplex along a digitally continuous monotone map. -/
@[expose]
def OrderedDigitalSimplex.map [LinearOrder Y] [LinearOrder Z] {f : Y → Z}
    (hf : DigitalContinuous κ μ f) (hmono : Monotone f) {q : ℕ}
    (s : OrderedDigitalSimplex κ q) : OrderedDigitalSimplex μ q where
  val := f ∘ s.val
  monotone := hmono.comp s.monotone
  adjOrEq i j := hf.map_adjOrEq (s.adjOrEq i j)

@[simp, grind =]
theorem OrderedDigitalSimplex.map_val [LinearOrder Y] [LinearOrder Z] {f : Y → Z}
    (hf : DigitalContinuous κ μ f) (hmono : Monotone f) {q : ℕ}
    (s : OrderedDigitalSimplex κ q) (i : Fin (q + 1)) :
    (s.map hf hmono).val i = f (s.val i) := rfl

/-- Reindexing an ordered digital `n`-simplex along an equality of dimensions `n = m`. -/
@[expose]
def OrderedDigitalSimplex.reindex [LinearOrder Y] {n m : ℕ} (h : n = m)
    (s : OrderedDigitalSimplex κ n) : OrderedDigitalSimplex κ m where
  val i := s.val (i.cast (congrArg (· + 1) h.symm))
  monotone _ _ hij := s.monotone hij
  adjOrEq i j := s.adjOrEq (i.cast (congrArg (· + 1) h.symm))
    (j.cast (congrArg (· + 1) h.symm))

@[simp]
theorem OrderedDigitalSimplex.reindex_val [LinearOrder Y] {n m : ℕ} (h : n = m)
    (s : OrderedDigitalSimplex κ n) (i : Fin (m + 1)) :
    (s.reindex h).val i = s.val (i.cast (congrArg (· + 1) h.symm)) := rfl

@[simp]
theorem OrderedDigitalSimplex.reindex_reindex [LinearOrder Y] {n m : ℕ} (h : n = m)
    (s : OrderedDigitalSimplex κ n) :
    (s.reindex h).reindex h.symm = s := by
  ext i; rfl

/-- Pushforward preserves degeneracy of ordered digital simplices. -/
theorem OrderedDigitalSimplex.isDegenerate_map [LinearOrder Y] [LinearOrder Z] {f : Y → Z}
    (hf : DigitalContinuous κ μ f) (hmono : Monotone f) {q : ℕ}
    {s : OrderedDigitalSimplex κ q} (hs : s.isDegenerate) :
    (s.map hf hmono).isDegenerate := by
  rcases hs with ⟨i, hi⟩
  exact ⟨i, congrArg f hi⟩

private theorem OrderedDigitalSimplex.map_face [LinearOrder Y] [LinearOrder Z] {f : Y → Z}
    (hf : DigitalContinuous κ μ f) (hmono : Monotone f) {q : ℕ} (i : Fin (q + 2))
    (s : OrderedDigitalSimplex κ (q + 1)) :
    (s.face i).map hf hmono = (s.map hf hmono).face i := by
  ext j; rfl

private theorem OrderedDigitalSimplex.map_frontFace [LinearOrder Y] [LinearOrder Z] {f : Y → Z}
    (hf : DigitalContinuous κ μ f) (hmono : Monotone f) (p q : ℕ)
    (s : OrderedDigitalSimplex κ (p + q)) :
    (s.frontFace p q).map hf hmono = (s.map hf hmono).frontFace p q := by
  ext i; rfl

private theorem OrderedDigitalSimplex.map_backFace [LinearOrder Y] [LinearOrder Z] {f : Y → Z}
    (hf : DigitalContinuous κ μ f) (hmono : Monotone f) (p q : ℕ)
    (s : OrderedDigitalSimplex κ (p + q)) :
    (s.backFace p q).map hf hmono = (s.map hf hmono).backFace p q := by
  ext j; rfl

private theorem face_castSucc_eq_face_succ_of_eq [LinearOrder Y] {q : ℕ}
    {s : OrderedDigitalSimplex κ (q + 1)} {j : Fin (q + 1)}
    (hj : s.val j.castSucc = s.val j.succ) :
    s.face j.castSucc = s.face j.succ := by
  ext k
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · simp [Fin.succAbove_castSucc_of_lt _ _ hlt, Fin.succAbove_succ_of_le _ _ hlt.le]
  · simp [hj.symm]
  · simp [Fin.succAbove_castSucc_of_le _ _ hgt.le, Fin.succAbove_succ_of_lt _ _ hgt]

private theorem face_isDegenerate_of_ne_castSucc_succ [LinearOrder Y] {q : ℕ}
    {s : OrderedDigitalSimplex κ (q + 1)} {j : Fin (q + 1)}
    (hj : s.val j.castSucc = s.val j.succ) {i : Fin (q + 2)}
    (hi1 : i ≠ j.castSucc) (hi2 : i ≠ j.succ) :
    (s.face i).isDegenerate := by
  have hlt_or_gt : i < j.castSucc ∨ j.succ < i := by
    rcases lt_trichotomy i j.castSucc with h1 | rfl | h2
    · exact Or.inl h1
    · exact absurd rfl hi1
    · rcases lt_trichotomy i j.succ with h3 | rfl | h4
      · exfalso; have := Fin.lt_def.mp h2; have := Fin.lt_def.mp h3
        simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
      · exact absurd rfl hi2
      · exact Or.inr h4
  rcases hlt_or_gt with hlt | hgt
  · have hj0 : j ≠ 0 := by
      intro h0; subst h0; exact not_lt.mpr (Fin.zero_le i) hlt
    have hjpos : 0 < j.1 := Fin.pos_iff_ne_zero.mpr hj0
    let j' : Fin q := j.pred hj0
    refine ⟨j', ?_⟩
    have hlt' : i.1 < j.1 := Fin.lt_def.mp hlt
    have hle1 : i ≤ j'.castSucc.castSucc := by
      rw [Fin.le_def]; simp only [j', Fin.val_castSucc, Fin.val_pred]; omega
    have hle2 : i ≤ j'.succ.castSucc := by
      rw [Fin.le_def]; simp only [j', Fin.val_castSucc, Fin.val_succ, Fin.val_pred]; omega
    simp only [OrderedDigitalSimplex.face_val, Fin.succAbove_of_le_castSucc _ _ hle1,
      Fin.succAbove_of_le_castSucc _ _ hle2]
    have hc1 : j'.castSucc.succ = j.castSucc := by ext; simp [j']; omega
    have hc2 : j'.succ.succ = j.succ := by ext; simp [j']
    rw [hc1, hc2, hj]
  · have hjl : j ≠ Fin.last q := by
      intro hl; subst hl; exact not_lt.mpr (Fin.le_last i) hgt
    let j' : Fin q := j.castPred hjl
    refine ⟨j', ?_⟩
    have hgt' : j.1 + 1 < i.1 := Fin.lt_def.mp hgt
    have hlt1 : j'.castSucc.castSucc < i := by
      rw [Fin.lt_def]; simp only [j', Fin.val_castSucc, Fin.coe_castPred]; omega
    have hlt2 : j'.succ.castSucc < i := by
      rw [Fin.lt_def]; simp only [j', Fin.val_castSucc, Fin.val_succ, Fin.coe_castPred]; omega
    simp only [OrderedDigitalSimplex.face_val, Fin.succAbove_of_castSucc_lt _ _ hlt1,
      Fin.succAbove_of_castSucc_lt _ _ hlt2]
    have hc1 : j'.castSucc.castSucc = j.castSucc := by ext; simp [j']
    have hc2 : j'.succ.castSucc = j.succ := by ext; simp [j']
    rw [hc1, hc2, hj]

private theorem face_face_eq_swap [LinearOrder Y] {q : ℕ} (s : OrderedDigitalSimplex κ (q + 2))
    (i : Fin (q + 3)) (j : Fin (q + 2)) :
    (s.face i).face j = (s.face (i.succAbove j)).face (j.predAbove i) := by
  ext k; simp [Fin.succAbove_succAbove_succAbove_predAbove]

end OrderedSimplex

/-! ### 2. Normalized Digital Cochains -/

section DigitalCochain

variable {Y : Type u} {F : Type w}

/-- The type of normalized digital `q`-cochains on `(Y, κ)` with values in `F`, consisting of
functions on ordered digital `q`-simplices vanishing on all degenerate simplices. -/
@[expose]
def DigitalCochain (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w) [AddCommGroup F] (q : ℕ) :
    Type (max u w) :=
  {c : OrderedDigitalSimplex κ q → F // ∀ s, s.isDegenerate → c s = 0}

instance instDFunLikeDigitalCochain (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w)
    [AddCommGroup F] (q : ℕ) :
    DFunLike (DigitalCochain κ F q) (OrderedDigitalSimplex κ q) (fun _ ↦ F) where
  coe c := c.1
  coe_injective _ _ h := Subtype.ext h

@[ext]
theorem DigitalCochain.ext {κ : SimpleGraph Y} [LinearOrder Y] [AddCommGroup F] {q : ℕ}
    {c₁ c₂ : DigitalCochain κ F q} (h : ∀ s, c₁ s = c₂ s) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

@[simp]
theorem DigitalCochain.coe_mk {κ : SimpleGraph Y} [LinearOrder Y] [AddCommGroup F] {q : ℕ}
    (c : OrderedDigitalSimplex κ q → F) (hc : ∀ s, s.isDegenerate → c s = 0)
    (s : OrderedDigitalSimplex κ q) :
    ((⟨c, hc⟩ : DigitalCochain κ F q) : OrderedDigitalSimplex κ q → F) s = c s := rfl

/-- Every normalized digital cochain vanishes on degenerate ordered digital simplices. -/
theorem DigitalCochain.map_of_isDegenerate {κ : SimpleGraph Y} [LinearOrder Y] [AddCommGroup F]
    {q : ℕ} (c : DigitalCochain κ F q) {s : OrderedDigitalSimplex κ q} (hs : s.isDegenerate) :
    c s = 0 :=
  c.2 s hs

section AddCommGroup

variable {κ : SimpleGraph Y} [LinearOrder Y] [AddCommGroup F] {q : ℕ}

instance instZeroDigitalCochain : Zero (DigitalCochain κ F q) where
  zero := ⟨0, fun _ _ ↦ rfl⟩

instance instAddDigitalCochain : Add (DigitalCochain κ F q) where
  add c₁ c₂ := ⟨fun s ↦ c₁ s + c₂ s, fun s hs ↦ by
    simp [c₁.map_of_isDegenerate hs, c₂.map_of_isDegenerate hs]⟩

instance instNegDigitalCochain : Neg (DigitalCochain κ F q) where
  neg c := ⟨fun s ↦ -c s, fun s hs ↦ by simp [c.map_of_isDegenerate hs]⟩

instance instSubDigitalCochain : Sub (DigitalCochain κ F q) where
  sub c₁ c₂ := ⟨fun s ↦ c₁ s - c₂ s, fun s hs ↦ by
    simp [c₁.map_of_isDegenerate hs, c₂.map_of_isDegenerate hs]⟩

instance instSMulNatDigitalCochain : SMul ℕ (DigitalCochain κ F q) where
  smul n c := ⟨fun s ↦ n • c s, fun s hs ↦ by simp [c.map_of_isDegenerate hs]⟩

instance instSMulIntDigitalCochain : SMul ℤ (DigitalCochain κ F q) where
  smul n c := ⟨fun s ↦ n • c s, fun s hs ↦ by simp [c.map_of_isDegenerate hs]⟩

instance instAddCommGroupDigitalCochain : AddCommGroup (DigitalCochain κ F q) :=
  Function.Injective.addCommGroup
    (DFunLike.coe : DigitalCochain κ F q → OrderedDigitalSimplex κ q → F)
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem DigitalCochain.zero_apply (s : OrderedDigitalSimplex κ q) :
    (0 : DigitalCochain κ F q) s = 0 := rfl

@[simp, grind =]
theorem DigitalCochain.add_apply (c₁ c₂ : DigitalCochain κ F q) (s : OrderedDigitalSimplex κ q) :
    (c₁ + c₂) s = c₁ s + c₂ s := rfl

@[simp, grind =]
theorem DigitalCochain.neg_apply (c : DigitalCochain κ F q) (s : OrderedDigitalSimplex κ q) :
    (-c) s = -c s := rfl

@[simp, grind =]
theorem DigitalCochain.sub_apply (c₁ c₂ : DigitalCochain κ F q) (s : OrderedDigitalSimplex κ q) :
    (c₁ - c₂) s = c₁ s - c₂ s := rfl

end AddCommGroup

section Module

variable {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}

instance instSMulDigitalCochain : SMul F (DigitalCochain κ F q) where
  smul a c := ⟨fun s ↦ a • c s, fun s hs ↦ by simp [c.map_of_isDegenerate hs]⟩

instance instModuleDigitalCochain : Module F (DigitalCochain κ F q) :=
  Function.Injective.module F
    ⟨⟨(DFunLike.coe : DigitalCochain κ F q → OrderedDigitalSimplex κ q → F), rfl⟩,
      fun _ _ ↦ rfl⟩
    DFunLike.coe_injective (fun _ _ ↦ rfl)

@[simp, grind =]
theorem DigitalCochain.smul_apply (a : F) (c : DigitalCochain κ F q)
    (s : OrderedDigitalSimplex κ q) :
    (a • c) s = a • c s := rfl

end Module

end DigitalCochain

/-! ### 3. Simplicial Coboundary, Cocycles, Coboundaries, and Cohomology -/

section CoboundaryAndCohomology

variable {Y : Type u} {F : Type w}

/-- The coboundary of a normalized digital cochain vanishes on degenerate simplices. -/
theorem digitalCoboundary_isDegenerate {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}
    (c : DigitalCochain κ F q) {s : OrderedDigitalSimplex κ (q + 1)} (hs : s.isDegenerate) :
    ∑ i : Fin (q + 2), (-1 : F) ^ (i : ℕ) * c (s.face i) = 0 := by
  rcases hs with ⟨j, hj⟩
  have h0 : ∀ i ∈ (Finset.univ : Finset (Fin (q + 2))),
      i ≠ j.castSucc → i ≠ j.succ → (-1 : F) ^ (i : ℕ) * c (s.face i) = 0 := by
    intro i _ hi1 hi2
    rw [c.map_of_isDegenerate (face_isDegenerate_of_ne_castSucc_succ hj hi1 hi2), mul_zero]
  rw [Finset.sum_eq_add j.castSucc j.succ (Fin.ne_of_lt Fin.castSucc_lt_succ)
    (fun i hi hne ↦ h0 i hi hne.1 hne.2)
    (fun h ↦ absurd (Finset.mem_univ _) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [face_castSucc_eq_face_succ_of_eq hj]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
  ring

/-- The simplicial coboundary operator `δ : C^q_κ(Y; F) →ₗ[F] C^{q+1}_κ(Y; F)`. -/
@[expose]
def digitalCoboundary (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w) [CommRing F] (q : ℕ) :
    DigitalCochain κ F q →ₗ[F] DigitalCochain κ F (q + 1) where
  toFun c :=
    ⟨fun s ↦ ∑ i : Fin (q + 2), (-1 : F) ^ (i : ℕ) * c (s.face i),
      fun _ hs ↦ digitalCoboundary_isDegenerate c hs⟩
  map_add' c₁ c₂ := by
    ext s
    change ∑ i : Fin (q + 2), (-1 : F) ^ (i : ℕ) * (c₁ (s.face i) + c₂ (s.face i)) =
      (∑ i : Fin (q + 2), (-1 : F) ^ (i : ℕ) * c₁ (s.face i)) +
      ∑ i : Fin (q + 2), (-1 : F) ^ (i : ℕ) * c₂ (s.face i)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    ext s
    change ∑ i : Fin (q + 2), (-1 : F) ^ (i : ℕ) * (a * c (s.face i)) =
      a * ∑ i : Fin (q + 2), (-1 : F) ^ (i : ℕ) * c (s.face i)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem digitalCoboundary_apply {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}
    (c : DigitalCochain κ F q) (s : OrderedDigitalSimplex κ (q + 1)) :
    digitalCoboundary κ F q c s =
      ∑ i : Fin (q + 2), (-1 : F) ^ (i : ℕ) * c (s.face i) := rfl

private theorem succAbove_val_add_predAbove_val {q : ℕ} (i : Fin (q + 3)) (j : Fin (q + 2)) :
    (i.succAbove j : ℕ) + (j.predAbove i : ℕ) + 1 = (i : ℕ) + (j : ℕ) ∨
      (i.succAbove j : ℕ) + (j.predAbove i : ℕ) = (i : ℕ) + (j : ℕ) + 1 := by
  rcases Fin.lt_or_le j.castSucc i with hlt | hle
  · left
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.predAbove_of_castSucc_lt _ _ hlt]
    have := Fin.lt_def.mp hlt; simp only [Fin.val_castSucc, Fin.val_pred] at *; omega
  · right
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.predAbove_of_le_castSucc _ _ hle]
    have := Fin.le_def.mp hle
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.coe_castPred] at *; omega

/-- Double coboundary vanishing `δ ∘ δ = 0` on normalized digital cochains. -/
theorem digitalCoboundary_comp_eq_zero (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w)
    [CommRing F] (q : ℕ) :
    digitalCoboundary κ F (q + 1) ∘ₗ digitalCoboundary κ F q = 0 := by
  ext c s
  simp only [LinearMap.comp_apply, digitalCoboundary_apply, LinearMap.zero_apply,
    DigitalCochain.zero_apply]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (s := Finset.univ)
    (fun p _ ↦ (p.1.succAbove p.2, p.2.predAbove p.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    dsimp only
    rw [face_face_eq_swap s i j, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    rcases succAbove_val_add_predAbove_val i j with h1 | h2
    · have : (i : ℕ) + (j : ℕ) = (i.succAbove j : ℕ) + (j.predAbove i : ℕ) + 1 := h1.symm
      rw [this, pow_succ]; ring
    · rw [h2, pow_succ]; ring
  · rintro ⟨i, j⟩ _ _ heq
    exact Fin.succAbove_ne i j (congrArg Prod.fst heq)
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨i, j⟩ _
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
      (Fin.predAbove_predAbove_succAbove i j)

/-- The `F`-submodule of digital `q`-cocycles `Z^q_κ(Y; F) = \ker(δ^q)`. -/
@[expose]
def DigitalCocycle (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w) [CommRing F] (q : ℕ) :
    Submodule F (DigitalCochain κ F q) :=
  LinearMap.ker (digitalCoboundary κ F q)

theorem digitalCocycle_def (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w) [CommRing F] (q : ℕ) :
    DigitalCocycle κ F q = LinearMap.ker (digitalCoboundary κ F q) := rfl

@[simp, grind =]
theorem mem_digitalCocycle_iff {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}
    {c : DigitalCochain κ F q} :
    c ∈ DigitalCocycle κ F q ↔ digitalCoboundary κ F q c = 0 := Iff.rfl

/-- The `F`-submodule of digital `q`-coboundaries `B^q_κ(Y; F)` (`0` for `q = 0`, and
`\mathrm{im}(δ^{q-1})` for `q ≥ 1`). -/
@[expose]
def DigitalCoboundary (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w) [CommRing F] :
    (q : ℕ) → Submodule F (DigitalCochain κ F q)
  | 0 => ⊥
  | n + 1 => LinearMap.range (digitalCoboundary κ F n)

@[simp]
theorem digitalCoboundary_zero (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w) [CommRing F] :
    DigitalCoboundary κ F 0 = ⊥ := rfl

@[simp]
theorem digitalCoboundary_succ (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w) [CommRing F]
    (n : ℕ) :
    DigitalCoboundary κ F (n + 1) = LinearMap.range (digitalCoboundary κ F n) := rfl

/-- Every digital `q`-coboundary is a digital `q`-cocycle: `B^q_κ(Y; F) ≤ Z^q_κ(Y; F)`. -/
theorem digitalCoboundary_le_digitalCocycle (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w)
    [CommRing F] (q : ℕ) :
    DigitalCoboundary κ F q ≤ DigitalCocycle κ F q := by
  cases q with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨c, rfl⟩
    rw [mem_digitalCocycle_iff]
    exact LinearMap.congr_fun (digitalCoboundary_comp_eq_zero κ F n) c

/-- The `q`-th digital simplicial cohomology `F`-module `H^q_κ(Y; F)`. -/
abbrev DigitalCohomology (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w) [CommRing F] (q : ℕ) :
    Type (max u w) :=
  DigitalCocycle κ F q ⧸ (DigitalCoboundary κ F q).comap (DigitalCocycle κ F q).subtype

/-- The digital cohomology class `[c] ∈ H^q_κ(Y; F)` represented by a digital `q`-cocycle `c`. -/
@[expose]
def cohomologyMk {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}
    (c : DigitalCochain κ F q) (hc : digitalCoboundary κ F q c = 0) :
    DigitalCohomology κ F q :=
  Submodule.Quotient.mk ⟨c, hc⟩

theorem cohomologyMk_def {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}
    (c : DigitalCochain κ F q) (hc : digitalCoboundary κ F q c = 0) :
    cohomologyMk c hc = Submodule.Quotient.mk ⟨c, hc⟩ := rfl

@[simp]
theorem cohomologyMk_eq_zero_iff {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}
    (c : DigitalCochain κ F q) (hc : digitalCoboundary κ F q c = 0) :
    cohomologyMk c hc = 0 ↔ c ∈ DigitalCoboundary κ F q := by
  simp [cohomologyMk, Submodule.Quotient.mk_eq_zero]

private theorem cohomologyMk_add {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}
    (c₁ c₂ : DigitalCochain κ F q) (hc₁ : digitalCoboundary κ F q c₁ = 0)
    (hc₂ : digitalCoboundary κ F q c₂ = 0) :
    cohomologyMk (c₁ + c₂) (by rw [map_add, hc₁, hc₂, add_zero]) =
      cohomologyMk c₁ hc₁ + cohomologyMk c₂ hc₂ := rfl

private theorem cohomologyMk_smul {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}
    (a : F) (c : DigitalCochain κ F q) (hc : digitalCoboundary κ F q c = 0) :
    cohomologyMk (a • c) (by rw [map_smul, hc, smul_zero]) =
      (RingHom.id F) a • cohomologyMk c hc := rfl

private theorem cohomology_induction_on {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {q : ℕ}
    {motive : DigitalCohomology κ F q → Prop}
    (h : ∀ (c : DigitalCochain κ F q) (hc : digitalCoboundary κ F q c = 0),
      motive (cohomologyMk c hc))
    (x : DigitalCocycle κ F q ⧸ (DigitalCoboundary κ F q).comap (DigitalCocycle κ F q).subtype) :
    motive x :=
  Quotient.inductionOn' x fun ⟨c, hc⟩ ↦ h c hc

end CoboundaryAndCohomology

/-! ### 4. Cup Product and Naturality -/

section CupProductAndNaturality

variable {Y : Type u} {Z : Type v} {W : Type*} {F : Type w}

/-- The cup product of normalized digital cochains vanishes on degenerate simplices. -/
theorem digitalCupProductCochain_isDegenerate {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F]
    {p q : ℕ} (c₁ : DigitalCochain κ F p) (c₂ : DigitalCochain κ F q)
    {s : OrderedDigitalSimplex κ (p + q)} (hs : s.isDegenerate) :
    c₁ (s.frontFace p q) * c₂ (s.backFace p q) = 0 := by
  rcases hs with ⟨i, hi⟩
  by_cases hip : i.1 < p
  · have hdeg : (s.frontFace p q).isDegenerate := ⟨⟨i.1, hip⟩, hi⟩
    rw [c₁.map_of_isDegenerate hdeg, zero_mul]
  · have hdeg : (s.backFace p q).isDegenerate := by
      refine ⟨⟨i.1 - p, by omega⟩, ?_⟩
      simp only [OrderedDigitalSimplex.backFace_val, Fin.val_castSucc, Fin.val_succ]
      have h1 : (⟨p + (i.1 - p), by omega⟩ : Fin (p + q + 1)) = i.castSucc := by ext; simp; omega
      have h2 : (⟨p + (i.1 - p + 1), by omega⟩ : Fin (p + q + 1)) = i.succ := by
        ext; simp; omega
      rw [h1, h2, hi]
    rw [c₂.map_of_isDegenerate hdeg, mul_zero]

/-- The Alexander–Whitney bilinear cup product on normalized digital cochains. -/
@[expose]
def digitalCupProductCochain (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w) [CommRing F]
    (p q : ℕ) :
    DigitalCochain κ F p →ₗ[F] DigitalCochain κ F q →ₗ[F] DigitalCochain κ F (p + q) where
  toFun c₁ :=
    { toFun := fun c₂ ↦
        ⟨fun s ↦ c₁ (s.frontFace p q) * c₂ (s.backFace p q),
          fun _ hs ↦ digitalCupProductCochain_isDegenerate c₁ c₂ hs⟩
      map_add' := fun c₂ c₂' ↦ by
        ext s
        change c₁ (s.frontFace p q) * (c₂ (s.backFace p q) + c₂' (s.backFace p q)) =
          c₁ (s.frontFace p q) * c₂ (s.backFace p q) +
          c₁ (s.frontFace p q) * c₂' (s.backFace p q)
        ring
      map_smul' := fun a c₂ ↦ by
        ext s
        change c₁ (s.frontFace p q) * (a * c₂ (s.backFace p q)) =
          a * (c₁ (s.frontFace p q) * c₂ (s.backFace p q))
        ring }
  map_add' c₁ c₁' := by
    ext c₂ s
    change (c₁ (s.frontFace p q) + c₁' (s.frontFace p q)) * c₂ (s.backFace p q) =
      c₁ (s.frontFace p q) * c₂ (s.backFace p q) +
      c₁' (s.frontFace p q) * c₂ (s.backFace p q)
    ring
  map_smul' a c₁ := by
    ext c₂ s
    change (a * c₁ (s.frontFace p q)) * c₂ (s.backFace p q) =
      a * (c₁ (s.frontFace p q) * c₂ (s.backFace p q))
    ring

@[simp, grind =]
theorem digitalCupProductCochain_apply {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {p q : ℕ}
    (c₁ : DigitalCochain κ F p) (c₂ : DigitalCochain κ F q)
    (s : OrderedDigitalSimplex κ (p + q)) :
    digitalCupProductCochain κ F p q c₁ c₂ s = c₁ (s.frontFace p q) * c₂ (s.backFace p q) := rfl

private theorem face_castAdd_frontFace {κ : SimpleGraph Y} [LinearOrder Y] {p q : ℕ}
    (s : OrderedDigitalSimplex κ (p + q + 1)) (i : Fin (p + 1)) :
    (s.face (finCongr (by omega) (i.castAdd (q + 1)))).frontFace p q =
      ((s.reindex (by omega)).frontFace (p + 1) q).face i.castSucc := by
  ext a
  simp only [OrderedDigitalSimplex.frontFace_val, OrderedDigitalSimplex.face_val,
    OrderedDigitalSimplex.reindex_val]
  by_cases hai : a < i
  · have hlt : (⟨a.1, by omega⟩ : Fin (p + q + 1)).castSucc <
        finCongr (by omega) (i.castAdd (q + 1)) := by
      rw [Fin.lt_def]; have := Fin.lt_def.mp hai; simp; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_castSucc_of_lt _ _ hai]
    exact congrArg s.val (Fin.ext rfl)
  · have hle : finCongr (by omega) (i.castAdd (q + 1)) ≤
        (⟨a.1, by omega⟩ : Fin (p + q + 1)).castSucc := by
      rw [Fin.le_def]; have := Fin.not_lt.mp hai; simp; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_castSucc_of_le _ _ (Fin.not_lt.mp hai)]
    exact congrArg s.val (Fin.ext (by dsimp))

private theorem face_castAdd_backFace {κ : SimpleGraph Y} [LinearOrder Y] {p q : ℕ}
    (s : OrderedDigitalSimplex κ (p + q + 1)) (i : Fin (p + 1)) :
    (s.face (finCongr (by omega) (i.castAdd (q + 1)))).backFace p q =
      (s.reindex (by omega)).backFace (p + 1) q := by
  ext b
  simp only [OrderedDigitalSimplex.backFace_val, OrderedDigitalSimplex.face_val,
    OrderedDigitalSimplex.reindex_val]
  have hle : finCongr (by omega) (i.castAdd (q + 1)) ≤
      (⟨p + b.1, by omega⟩ : Fin (p + q + 1)).castSucc := by
    rw [Fin.le_def]; simp; omega
  rw [Fin.succAbove_of_le_castSucc _ _ hle]
  exact congrArg s.val (Fin.ext (by dsimp; omega))

private theorem face_natAdd_frontFace {κ : SimpleGraph Y} [LinearOrder Y] {p q : ℕ}
    (s : OrderedDigitalSimplex κ (p + q + 1)) (j : Fin (q + 1)) :
    (s.face (finCongr (by omega) (j.natAdd (p + 1)))).frontFace p q =
      s.frontFace p (q + 1) := by
  ext a
  simp only [OrderedDigitalSimplex.frontFace_val, OrderedDigitalSimplex.face_val]
  have hlt : (⟨a.1, by omega⟩ : Fin (p + q + 1)).castSucc <
      finCongr (by omega) (j.natAdd (p + 1)) := by
    rw [Fin.lt_def]; simp; omega
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
  rfl

private theorem face_natAdd_backFace {κ : SimpleGraph Y} [LinearOrder Y] {p q : ℕ}
    (s : OrderedDigitalSimplex κ (p + q + 1)) (j : Fin (q + 1)) :
    (s.face (finCongr (by omega) (j.natAdd (p + 1)))).backFace p q =
      (s.backFace p (q + 1)).face j.succ := by
  ext b
  simp only [OrderedDigitalSimplex.backFace_val, OrderedDigitalSimplex.face_val]
  by_cases hbj : j < b
  · have hle : finCongr (by omega) (j.natAdd (p + 1)) ≤
        (⟨p + b.1, by omega⟩ : Fin (p + q + 1)).castSucc := by
      rw [Fin.le_def]; have := Fin.lt_def.mp hbj; simp; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_succ_of_lt _ _ hbj]
    exact congrArg s.val (Fin.ext (by dsimp; omega))
  · have hlt : (⟨p + b.1, by omega⟩ : Fin (p + q + 1)).castSucc <
        finCongr (by omega) (j.natAdd (p + 1)) := by
      rw [Fin.lt_def]; have := Fin.not_lt.mp hbj; simp; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.succAbove_succ_of_le _ _ (Fin.not_lt.mp hbj)]
    exact congrArg s.val (Fin.ext (by dsimp))

private theorem frontFace_last_eq_frontFace {κ : SimpleGraph Y} [LinearOrder Y] {p q : ℕ}
    (s : OrderedDigitalSimplex κ (p + q + 1)) :
    ((s.reindex (by omega)).frontFace (p + 1) q).face (Fin.last (p + 1)) =
      s.frontFace p (q + 1) := by
  ext a
  simp only [OrderedDigitalSimplex.face_val, OrderedDigitalSimplex.frontFace_val,
    OrderedDigitalSimplex.reindex_val, Fin.succAbove_last]
  exact congrArg s.val (Fin.ext rfl)

private theorem backFace_eq_backFace_zero {κ : SimpleGraph Y} [LinearOrder Y] {p q : ℕ}
    (s : OrderedDigitalSimplex κ (p + q + 1)) :
    (s.reindex (by omega)).backFace (p + 1) q =
      (s.backFace p (q + 1)).face 0 := by
  ext b
  simp only [OrderedDigitalSimplex.backFace_val, OrderedDigitalSimplex.reindex_val,
    OrderedDigitalSimplex.face_val, Fin.zero_succAbove]
  exact congrArg s.val (Fin.ext (by dsimp; omega))

/-- Graded Leibniz rule `δ(c₁ ∪ c₂) = (δ c₁) ∪ c₂ + (-1)^p (c₁ ∪ δ c₂)` on normalized
digital cochains. -/
theorem digitalCoboundary_cup {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {p q : ℕ}
    (c₁ : DigitalCochain κ F p) (c₂ : DigitalCochain κ F q)
    (s : OrderedDigitalSimplex κ (p + q + 1)) :
    digitalCoboundary κ F (p + q) (digitalCupProductCochain κ F p q c₁ c₂) s =
      digitalCupProductCochain κ F (p + 1) q (digitalCoboundary κ F p c₁) c₂
        (s.reindex (by omega)) +
      (-1 : F) ^ p * digitalCupProductCochain κ F p (q + 1) c₁
        (digitalCoboundary κ F q c₂) s := by
  have h1 : p + q + 2 = (p + 1) + (q + 1) := by omega
  simp only [digitalCoboundary_apply, digitalCupProductCochain_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Fintype.sum_equiv (finCongr h1)
    (fun k ↦ (-1 : F) ^ (k : ℕ) * (c₁ ((s.face k).frontFace p q) * c₂ ((s.face k).backFace p q)))
    (fun k ↦ (-1 : F) ^ (((finCongr h1).symm k : Fin (p + q + 2)) : ℕ) *
      (c₁ ((s.face ((finCongr h1).symm k)).frontFace p q) *
        c₂ ((s.face ((finCongr h1).symm k)).backFace p q)))
    (fun k ↦ by simp)]
  rw [Fin.sum_univ_add]
  have hsum1 :
      (∑ i : Fin (p + 1),
        (-1 : F) ^ (((finCongr h1).symm (i.castAdd (q + 1)) : Fin (p + q + 2)) : ℕ) *
          (c₁ ((s.face ((finCongr h1).symm (i.castAdd (q + 1)))).frontFace p q) *
            c₂ ((s.face ((finCongr h1).symm (i.castAdd (q + 1)))).backFace p q))) =
      ∑ i : Fin (p + 1),
        (-1 : F) ^ (i.castSucc : ℕ) *
          c₁ (((s.reindex (by omega)).frontFace (p + 1) q).face i.castSucc) *
          c₂ ((s.reindex (by omega)).backFace (p + 1) q) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : (finCongr h1).symm (i.castAdd (q + 1)) =
        finCongr (by omega) (i.castAdd (q + 1)) := by ext; simp
    rw [hidx, face_castAdd_frontFace, face_castAdd_backFace]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc]
    ring
  have hsum2 :
      (∑ j : Fin (q + 1),
        (-1 : F) ^ (((finCongr h1).symm (j.natAdd (p + 1)) : Fin (p + q + 2)) : ℕ) *
          (c₁ ((s.face ((finCongr h1).symm (j.natAdd (p + 1)))).frontFace p q) *
            c₂ ((s.face ((finCongr h1).symm (j.natAdd (p + 1)))).backFace p q))) =
      ∑ j : Fin (q + 1),
        (-1 : F) ^ p * (c₁ (s.frontFace p (q + 1)) *
          ((-1 : F) ^ (j.succ : ℕ) * c₂ ((s.backFace p (q + 1)).face j.succ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : (finCongr h1).symm (j.natAdd (p + 1)) =
        finCongr (by omega) (j.natAdd (p + 1)) := by ext; simp
    rw [hidx, face_natAdd_frontFace, face_natAdd_backFace]
    simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
    have hadd : p + 1 + j.1 = p + (j.1 + 1) := by omega
    rw [hadd, pow_add]; ring
  rw [hsum1, hsum2, Fin.sum_univ_castSucc (n := p + 1), Fin.sum_univ_succ (n := q + 1),
    frontFace_last_eq_frontFace, backFace_eq_backFace_zero]
  simp only [Fin.val_last, Fin.val_zero, pow_zero, pow_succ]
  ring

/-- The cup product of two digital cocycles is a digital cocycle. -/
theorem digitalCoboundary_cup_eq_zero {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {p q : ℕ}
    {c₁ : DigitalCochain κ F p} {c₂ : DigitalCochain κ F q}
    (hc₁ : digitalCoboundary κ F p c₁ = 0) (hc₂ : digitalCoboundary κ F q c₂ = 0) :
    digitalCoboundary κ F (p + q) (digitalCupProductCochain κ F p q c₁ c₂) = 0 := by
  ext s
  rw [digitalCoboundary_cup, hc₁, hc₂]
  simp

private theorem eq_rec_digitalCoboundary_mem {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F]
    {m d : ℕ} (hd : m + 1 = d) (u : DigitalCochain κ F m) :
    (hd ▸ digitalCoboundary κ F m u) ∈ DigitalCoboundary κ F d := by
  subst hd; exact ⟨u, rfl⟩

private theorem eq_rec_digitalCoboundary_apply {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F]
    {m d : ℕ} (hd : m + 1 = d) (u : DigitalCochain κ F m) (t : OrderedDigitalSimplex κ d) :
    (hd ▸ digitalCoboundary κ F m u) t =
      digitalCoboundary κ F m u (t.reindex hd.symm) := by
  subst hd; congr 1

private theorem cupProductCochain_mem_coboundary_right {κ : SimpleGraph Y} [LinearOrder Y]
    [CommRing F] {p q : ℕ} {c₁ : DigitalCochain κ F p} (hc₁ : digitalCoboundary κ F p c₁ = 0)
    {c₂ : DigitalCochain κ F q} (hb₂ : c₂ ∈ DigitalCoboundary κ F q) :
    digitalCupProductCochain κ F p q c₁ c₂ ∈ DigitalCoboundary κ F (p + q) := by
  cases q with
  | zero =>
    rw [digitalCoboundary_zero, Submodule.mem_bot] at hb₂
    subst hb₂; simp
  | succ m =>
    rcases hb₂ with ⟨b₂, rfl⟩
    refine ⟨((-1 : F) ^ p) • digitalCupProductCochain κ F p m c₁ b₂, ?_⟩
    ext s
    rw [map_smul, DigitalCochain.smul_apply, smul_eq_mul]
    refine (congrArg ((-1 : F) ^ p * ·) (digitalCoboundary_cup c₁ b₂ s)).trans ?_
    rw [hc₁, map_zero, LinearMap.zero_apply, DigitalCochain.zero_apply, zero_add,
      ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp

private theorem cupProductCochain_mem_coboundary_left {κ : SimpleGraph Y} [LinearOrder Y]
    [CommRing F] {p q : ℕ} {c₁ : DigitalCochain κ F p} (hb₁ : c₁ ∈ DigitalCoboundary κ F p)
    {c₂ : DigitalCochain κ F q} (hc₂ : digitalCoboundary κ F q c₂ = 0) :
    digitalCupProductCochain κ F p q c₁ c₂ ∈ DigitalCoboundary κ F (p + q) := by
  cases p with
  | zero =>
    rw [digitalCoboundary_zero, Submodule.mem_bot] at hb₁
    subst hb₁; simp
  | succ n =>
    rcases hb₁ with ⟨b₁, rfl⟩
    have hd : (n + q) + 1 = (n + 1) + q := by omega
    have heq : digitalCupProductCochain κ F (n + 1) q (digitalCoboundary κ F n b₁) c₂ =
        hd ▸ digitalCoboundary κ F (n + q) (digitalCupProductCochain κ F n q b₁ c₂) := by
      ext t
      rw [eq_rec_digitalCoboundary_apply hd]
      have hcb := digitalCoboundary_cup b₁ c₂ (t.reindex hd.symm)
      rw [hc₂, map_zero, DigitalCochain.zero_apply, mul_zero, add_zero,
        OrderedDigitalSimplex.reindex_reindex] at hcb
      exact hcb.symm
    rw [heq]
    exact eq_rec_digitalCoboundary_mem hd _

private def digitalCupProductCocycle (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w)
    [CommRing F] (p q : ℕ) :
    DigitalCocycle κ F p →ₗ[F] DigitalCocycle κ F q →ₗ[F] DigitalCohomology κ F (p + q) where
  toFun x :=
    { toFun := fun y ↦ cohomologyMk
        (digitalCupProductCochain κ F p q x.1 y.1)
        (digitalCoboundary_cup_eq_zero x.2 y.2)
      map_add' := fun _ _ ↦ by
        simp only [Submodule.coe_add, map_add]; exact cohomologyMk_add _ _ _ _
      map_smul' := fun a _ ↦ by
        simp only [Submodule.coe_smul, map_smul]; exact cohomologyMk_smul a _ _ }
  map_add' _ _ := by
    ext; simp only [LinearMap.add_apply, Submodule.coe_add, map_add]
    exact cohomologyMk_add _ _ _ _
  map_smul' a _ := by
    ext; simp only [LinearMap.smul_apply, Submodule.coe_smul, map_smul]
    exact cohomologyMk_smul a _ _

private noncomputable def digitalCupProductLeftCocycle (κ : SimpleGraph Y) [LinearOrder Y]
    (F : Type w) [CommRing F] (p q : ℕ) :
    DigitalCocycle κ F p →ₗ[F] DigitalCohomology κ F q →ₗ[F] DigitalCohomology κ F (p + q) where
  toFun x := Submodule.liftQ _ (digitalCupProductCocycle κ F p q x) fun y hy ↦ by
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hy
    rw [LinearMap.mem_ker]
    change cohomologyMk _ _ = 0
    exact (cohomologyMk_eq_zero_iff _ _).mpr (cupProductCochain_mem_coboundary_right x.2 hy)
  map_add' x₁ x₂ := by
    ext y
    exact LinearMap.congr_fun (map_add (digitalCupProductCocycle κ F p q) x₁ x₂) y
  map_smul' a x := by
    ext y
    exact LinearMap.congr_fun (map_smul (digitalCupProductCocycle κ F p q) a x) y

/-- The bilinear cup product `⌣ : H^p_κ(Y; F) →ₗ[F] H^q_κ(Y; F) →ₗ[F] H^{p+q}_κ(Y; F)` on
digital simplicial cohomology. -/
noncomputable def digitalCupProduct (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w)
    [CommRing F] (p q : ℕ) :
    DigitalCohomology κ F p →ₗ[F] DigitalCohomology κ F q →ₗ[F] DigitalCohomology κ F (p + q) :=
  Submodule.liftQ _ (digitalCupProductLeftCocycle κ F p q) fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
    ext y
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.zero_apply]
    change cohomologyMk _ _ = 0
    exact (cohomologyMk_eq_zero_iff _ _).mpr (cupProductCochain_mem_coboundary_left hx y.2)

@[simp]
theorem digitalCupProduct_mk {κ : SimpleGraph Y} [LinearOrder Y] [CommRing F] {p q : ℕ}
    (c₁ : DigitalCochain κ F p) (hc₁ : digitalCoboundary κ F p c₁ = 0)
    (c₂ : DigitalCochain κ F q) (hc₂ : digitalCoboundary κ F q c₂ = 0) :
    digitalCupProduct κ F p q (cohomologyMk c₁ hc₁) (cohomologyMk c₂ hc₂) =
      cohomologyMk (digitalCupProductCochain κ F p q c₁ c₂)
        (digitalCoboundary_cup_eq_zero hc₁ hc₂) := by
  simp [digitalCupProduct, digitalCupProductLeftCocycle, digitalCupProductCocycle, cohomologyMk]

/-- Contravariant pullback of normalized digital `q`-cochains along a digitally continuous
monotone map `f : Y → Z`. -/
@[expose]
def pullbackDigitalCochain {κ : SimpleGraph Y} {μ : SimpleGraph Z} [LinearOrder Y] [LinearOrder Z]
    {f : Y → Z} (hf : DigitalContinuous κ μ f) (hmono : Monotone f) (F : Type w)
    [CommRing F] (q : ℕ) :
    DigitalCochain μ F q →ₗ[F] DigitalCochain κ F q where
  toFun c :=
    ⟨fun s ↦ c (s.map hf hmono),
      fun _ hs ↦ c.map_of_isDegenerate (OrderedDigitalSimplex.isDegenerate_map hf hmono hs)⟩
  map_add' c₁ c₂ := by ext s; rfl
  map_smul' a c := by ext s; rfl

@[simp, grind =]
theorem pullbackDigitalCochain_apply {κ : SimpleGraph Y} {μ : SimpleGraph Z} [LinearOrder Y]
    [LinearOrder Z] [CommRing F] {f : Y → Z} (hf : DigitalContinuous κ μ f)
    (hmono : Monotone f) {q : ℕ} (c : DigitalCochain μ F q)
    (s : OrderedDigitalSimplex κ q) :
    pullbackDigitalCochain hf hmono F q c s = c (s.map hf hmono) := rfl

/-- Pullback of digital cochains commutes with the simplicial coboundary operator `δ`. -/
theorem pullbackDigitalCochain_coboundary {κ : SimpleGraph Y} {μ : SimpleGraph Z} [LinearOrder Y]
    [LinearOrder Z] {f : Y → Z} (hf : DigitalContinuous κ μ f) (hmono : Monotone f)
    (F : Type w) [CommRing F] (q : ℕ) (c : DigitalCochain μ F q) :
    digitalCoboundary κ F q (pullbackDigitalCochain hf hmono F q c) =
      pullbackDigitalCochain hf hmono F (q + 1) (digitalCoboundary μ F q c) := by
  ext s
  simp only [digitalCoboundary_apply, pullbackDigitalCochain_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OrderedDigitalSimplex.map_face]

/-- Pullback of digital cochains preserves the Alexander–Whitney cup product. -/
theorem pullbackDigitalCochain_cup {κ : SimpleGraph Y} {μ : SimpleGraph Z} [LinearOrder Y]
    [LinearOrder Z] {f : Y → Z} (hf : DigitalContinuous κ μ f) (hmono : Monotone f)
    (F : Type w) [CommRing F] (p q : ℕ) (c₁ : DigitalCochain μ F p) (c₂ : DigitalCochain μ F q) :
    pullbackDigitalCochain hf hmono F (p + q) (digitalCupProductCochain μ F p q c₁ c₂) =
      digitalCupProductCochain κ F p q
        (pullbackDigitalCochain hf hmono F p c₁)
        (pullbackDigitalCochain hf hmono F q c₂) := by
  ext s
  simp only [pullbackDigitalCochain_apply, digitalCupProductCochain_apply,
    OrderedDigitalSimplex.map_frontFace, OrderedDigitalSimplex.map_backFace]

/-- Pullback of a digital cocycle is a digital cocycle. -/
theorem pullbackDigitalCochain_coboundary_eq_zero {κ : SimpleGraph Y} {μ : SimpleGraph Z}
    [LinearOrder Y] [LinearOrder Z] [CommRing F] {f : Y → Z} (hf : DigitalContinuous κ μ f)
    (hmono : Monotone f) {q : ℕ} {c : DigitalCochain μ F q}
    (hc : digitalCoboundary μ F q c = 0) :
    digitalCoboundary κ F q (pullbackDigitalCochain hf hmono F q c) = 0 := by
  rw [pullbackDigitalCochain_coboundary, hc, map_zero]

private theorem pullbackDigitalCochain_mem_coboundary {κ : SimpleGraph Y} {μ : SimpleGraph Z}
    [LinearOrder Y] [LinearOrder Z] [CommRing F] {f : Y → Z} (hf : DigitalContinuous κ μ f)
    (hmono : Monotone f) {q : ℕ} {c : DigitalCochain μ F q}
    (hb : c ∈ DigitalCoboundary μ F q) :
    pullbackDigitalCochain hf hmono F q c ∈ DigitalCoboundary κ F q := by
  cases q with
  | zero =>
    rw [digitalCoboundary_zero, Submodule.mem_bot] at hb
    subst hb; simp
  | succ n =>
    rcases hb with ⟨b, rfl⟩
    exact ⟨pullbackDigitalCochain hf hmono F n b, pullbackDigitalCochain_coboundary hf hmono F n b⟩

private def pullbackDigitalCocycle {κ : SimpleGraph Y} {μ : SimpleGraph Z} [LinearOrder Y]
    [LinearOrder Z] {f : Y → Z} (hf : DigitalContinuous κ μ f) (hmono : Monotone f)
    (F : Type w) [CommRing F] (q : ℕ) :
    DigitalCocycle μ F q →ₗ[F] DigitalCohomology κ F q where
  toFun x := cohomologyMk
    (pullbackDigitalCochain hf hmono F q x.1)
    (pullbackDigitalCochain_coboundary_eq_zero hf hmono x.2)
  map_add' _ _ := by
    simp only [Submodule.coe_add, map_add]; exact cohomologyMk_add _ _ _ _
  map_smul' a _ := by
    simp only [Submodule.coe_smul, map_smul]; exact cohomologyMk_smul a _ _

/-- The induced contravariant pullback map `f^* : H^q_μ(Z; F) →ₗ[F] H^q_κ(Y; F)` on digital
simplicial cohomology along a digitally continuous monotone map `f : Y → Z`. -/
noncomputable def pullbackDigitalCohomology {κ : SimpleGraph Y} {μ : SimpleGraph Z} [LinearOrder Y]
    [LinearOrder Z] {f : Y → Z} (hf : DigitalContinuous κ μ f) (hmono : Monotone f)
    (F : Type w) [CommRing F] (q : ℕ) :
    DigitalCohomology μ F q →ₗ[F] DigitalCohomology κ F q :=
  Submodule.liftQ _ (pullbackDigitalCocycle hf hmono F q) fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
    rw [LinearMap.mem_ker]
    change cohomologyMk _ _ = 0
    exact (cohomologyMk_eq_zero_iff _ _).mpr (pullbackDigitalCochain_mem_coboundary hf hmono hx)

@[simp]
theorem pullbackDigitalCohomology_mk {κ : SimpleGraph Y} {μ : SimpleGraph Z} [LinearOrder Y]
    [LinearOrder Z] [CommRing F] {f : Y → Z} (hf : DigitalContinuous κ μ f)
    (hmono : Monotone f) {q : ℕ} (c : DigitalCochain μ F q)
    (hc : digitalCoboundary μ F q c = 0) :
    pullbackDigitalCohomology hf hmono F q (cohomologyMk c hc) =
      cohomologyMk (pullbackDigitalCochain hf hmono F q c)
        (pullbackDigitalCochain_coboundary_eq_zero hf hmono hc) := by
  simp [pullbackDigitalCohomology, pullbackDigitalCocycle, cohomologyMk]

/-- Naturality of the digital cup product under pullback: `f^*(x ⌣ y) = f^*(x) ⌣ f^*(y)`. -/
theorem pullbackDigitalCohomology_cup {κ : SimpleGraph Y} {μ : SimpleGraph Z} [LinearOrder Y]
    [LinearOrder Z] {f : Y → Z} (hf : DigitalContinuous κ μ f) (hmono : Monotone f)
    (F : Type w) [CommRing F] (p q : ℕ)
    (x : DigitalCohomology μ F p) (y : DigitalCohomology μ F q) :
    pullbackDigitalCohomology hf hmono F (p + q) (digitalCupProduct μ F p q x y) =
      digitalCupProduct κ F p q
        (pullbackDigitalCohomology hf hmono F p x)
        (pullbackDigitalCohomology hf hmono F q y) := by
  induction x using cohomology_induction_on with
  | h c₁ hc₁ =>
    induction y using cohomology_induction_on with
    | h c₂ hc₂ =>
      simp [pullbackDigitalCochain_cup]

/-- Functoriality on identities: `(id)^* = id` on digital simplicial cohomology. -/
@[simp]
theorem pullbackDigitalCohomology_id (κ : SimpleGraph Y) [LinearOrder Y] (F : Type w)
    [CommRing F] (q : ℕ) (x : DigitalCohomology κ F q) :
    pullbackDigitalCohomology (digitalContinuous_id κ) monotone_id F q x = x := by
  induction x using cohomology_induction_on with
  | h c hc =>
    rw [pullbackDigitalCohomology_mk]
    congr 1

/-- Contravariant functoriality on compositions: `(g ∘ f)^* = f^* ∘ g^*` on digital
simplicial cohomology. -/
theorem pullbackDigitalCohomology_comp {κ : SimpleGraph Y} {μ : SimpleGraph Z}
    {ν : SimpleGraph W} [LinearOrder Y] [LinearOrder Z] [LinearOrder W] {g : Z → W} {f : Y → Z}
    (hg : DigitalContinuous μ ν g) (hg_mono : Monotone g)
    (hf : DigitalContinuous κ μ f) (hf_mono : Monotone f)
    (F : Type w) [CommRing F] (q : ℕ) (x : DigitalCohomology ν F q) :
    pullbackDigitalCohomology (hg.comp hf) (hg_mono.comp hf_mono) F q x =
      pullbackDigitalCohomology hf hf_mono F q
        (pullbackDigitalCohomology hg hg_mono F q x) := by
  induction x using cohomology_induction_on with
  | h c hc =>
    rw [pullbackDigitalCohomology_mk, pullbackDigitalCohomology_mk, pullbackDigitalCohomology_mk]
    congr 1

end CupProductAndNaturality

/-! ### 5. Base Cohomology Theorems -/

section BaseTheorems

variable {Y : Type u} {κ : SimpleGraph Y} [LinearOrder Y] {F : Type w} [CommRing F]

private def orderedEdgeSimplex {u v : Y} (hadj : κ.Adj u v) (huv : u ≤ v) :
    OrderedDigitalSimplex κ 1 where
  val i := if i = 0 then u else v
  monotone i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  adjOrEq i j := by
    fin_cases i <;> fin_cases j
    · exact κ.adjOrEq_refl u
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj)
    · exact SimpleGraph.adjOrEq_iff.mpr (Or.inl hadj.symm)
    · exact κ.adjOrEq_refl v

private theorem digitalCoboundary_zero_orderedEdgeSimplex (c : DigitalCochain κ F 0)
    {u v : Y} (hadj : κ.Adj u v) (huv : u ≤ v) :
    digitalCoboundary κ F 0 c (orderedEdgeSimplex hadj huv) =
      c (OrderedDigitalSimplex.vertex κ v) - c (OrderedDigitalSimplex.vertex κ u) := by
  rw [digitalCoboundary_apply, Fin.sum_univ_two]
  have hf0 : (orderedEdgeSimplex hadj huv).face 0 = OrderedDigitalSimplex.vertex κ v := by
    ext i; fin_cases i; rfl
  have hf1 : (orderedEdgeSimplex hadj huv).face 1 = OrderedDigitalSimplex.vertex κ u := by
    ext i; fin_cases i; rfl
  rw [hf0, hf1]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
  ring

/-- A normalized digital `0`-cochain on a digitally connected image `(Y, κ)` is a cocycle if
and only if it takes the same value on every vertex `0`-simplex. -/
theorem digitalCoboundary_zero_eq_zero_iff_const_on_connected
    (hconn : Connected κ) (c : DigitalCochain κ F 0) :
    digitalCoboundary κ F 0 c = 0 ↔
      ∀ u v : Y, c (OrderedDigitalSimplex.vertex κ u) = c (OrderedDigitalSimplex.vertex κ v) := by
  constructor
  · intro hδ u v
    obtain ⟨w⟩ := hconn.preconnected u v
    induction w with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      rcases le_total a b with hle | hle
      · have h0 := congrArg (fun d ↦ d (orderedEdgeSimplex hadj hle)) hδ
        rw [digitalCoboundary_zero_orderedEdgeSimplex, DigitalCochain.zero_apply, sub_eq_zero] at h0
        exact h0.symm.trans ih
      · have h0 := congrArg (fun d ↦ d (orderedEdgeSimplex hadj.symm hle)) hδ
        rw [digitalCoboundary_zero_orderedEdgeSimplex, DigitalCochain.zero_apply, sub_eq_zero] at h0
        exact h0.trans ih
  · intro hconst
    ext s
    rw [digitalCoboundary_apply, Fin.sum_univ_two, DigitalCochain.zero_apply]
    have hf0 : s.face 0 = OrderedDigitalSimplex.vertex κ (s.val 1) := by
      ext i; fin_cases i; rfl
    have hf1 : s.face 1 = OrderedDigitalSimplex.vertex κ (s.val 0) := by
      ext i; fin_cases i; rfl
    rw [hf0, hf1, hconst (s.val 1) (s.val 0)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
    ring

/-- Higher digital simplicial cohomology `H^q_⊥(PUnit; F)` of a single point vanishes (`q ≥ 1`). -/
theorem subsingleton_digitalCohomology_punit {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (DigitalCohomology (⊥ : SimpleGraph PUnit) F q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hcochain : Subsingleton (DigitalCochain (⊥ : SimpleGraph PUnit) F (n + 1)) := by
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    ext s
    have hdeg : s.isDegenerate := ⟨0, Subsingleton.elim _ _⟩
    rw [c₁.map_of_isDegenerate hdeg, c₂.map_of_isDegenerate hdeg]
  refine ⟨fun x y ↦ ?_⟩
  induction x using cohomology_induction_on with
  | h c₁ hc₁ =>
    induction y using cohomology_induction_on with
    | h c₂ hc₂ =>
      have hc : c₁ = c₂ := @Subsingleton.elim _ hcochain c₁ c₂
      subst hc
      rfl

/-- Left annihilation of the digital cup product by zero cohomology classes. -/
theorem digitalCohomology_cup_zero_left {p q : ℕ} (y : DigitalCohomology κ F q) :
    digitalCupProduct κ F p q 0 y = 0 := by
  rw [map_zero]; rfl

/-- Right annihilation of the digital cup product by zero cohomology classes. -/
@[simp]
theorem digitalCohomology_cup_zero_right {p q : ℕ} (x : DigitalCohomology κ F p) :
    digitalCupProduct κ F p q x 0 = 0 :=
  map_zero (digitalCupProduct κ F p q x)

end BaseTheorems

end DigitalTopology
