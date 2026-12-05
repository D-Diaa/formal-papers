module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeProductLattice.Action
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Data.ZMod.Basic

/-!
# Burger--Mozes--Wise (BMW) Groups and Tree-Product Lattice Actions

Construction of matched pairs of free groups (`BMWGroup D`) from geometric square-complex data,
their finite-index parity-preserving subgroups (`BMWGroup.evenSubgroup D`) acting freely,
cocompactly, and without edge inversions on products of regular Cayley trees, together with legal
edge-colorings, local permutations, alternating-group containment, and finite generation.

## Main declarations

- `Group.BurgerMozes.BMWSquareComplex`: geometric square-complex datum
  `Φ : (A × Bool) × (B × Bool) ≃ (B × Bool) × (A × Bool)`
  satisfying left/right inversion symmetries.
- `Group.BurgerMozes.BMWGroup`: matched-pair group generated inside
  `Equiv.Perm (FreeGroup A × FreeGroup B)`, with normal form
  `BMWGroup.normalFormEquiv : BMWGroup D ≃ FreeGroup A × FreeGroup B`, universal property
  `BMWGroup.lift`, canonical tree-automorphism projections `BMWGroup.pr₁` and `BMWGroup.pr₂`, and
  finite generation `BMWGroup.instFG`.
- `Group.BurgerMozes.BMWGroup.evenSubgroup`,
  `Group.BurgerMozes.BMWGroup.isFreeCocompactTreeProductAction_evenSubgroup`: finite-index
  parity-preserving subgroup acting freely, cocompactly, and without edge inversions on
  `freeCayleyTree A × freeCayleyTree B`.
- `Group.BurgerMozes.freeCayleyColor`, `Group.BurgerMozes.localPerm`,
  `Group.BurgerMozes.localPerm_mem_alternatingGroup_of_even_stepPermA`: legal `2|A|`-edge-coloring
  of `freeCayleyTree A`, local permutations, and alternating-group containment for
  `evenSubgroup D`.
-/

@[expose] public section

open SimpleGraph

namespace Group.BurgerMozes

/-! ### 1. Signed Letters and Geometric Square-Complex Data (`BMWSquareComplex`) -/

section BMWCore

/-- Invert the orientation of a signed free-group letter `(a, s)`. -/
def invLetter {α : Type*} (l : α × Bool) : α × Bool := (l.1, !l.2)

@[simp] lemma invLetter_fst {α : Type*} (l : α × Bool) : (invLetter l).1 = l.1 := rfl

@[simp] lemma invLetter_snd {α : Type*} (l : α × Bool) : (invLetter l).2 = !l.2 := rfl

@[simp] lemma invLetter_mk {α : Type*} (a : α) (s : Bool) : invLetter (a, s) = (a, !s) := rfl

@[simp] lemma invLetter_invLetter {α : Type*} (l : α × Bool) : invLetter (invLetter l) = l := by
  cases l with
  | mk a b => cases b <;> rfl

/-- Evaluate a signed letter `(a, s)` in `FreeGroup α`. -/
def signedGen {α : Type*} (l : α × Bool) : FreeGroup α :=
  if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹

@[simp] lemma signedGen_true {α : Type*} (a : α) : signedGen (a, true) = FreeGroup.of a := rfl

@[simp] lemma signedGen_false {α : Type*} (a : α) :
    signedGen (a, false) = (FreeGroup.of a)⁻¹ := rfl

@[simp] lemma signedGen_invLetter {α : Type*} (l : α × Bool) :
    signedGen (invLetter l) = (signedGen l)⁻¹ := by
  cases l with
  | mk a b => cases b <;> simp [signedGen, invLetter]

lemma signedGen_eq_mk {α : Type*} (l : α × Bool) : signedGen l = FreeGroup.mk [l] := by
  cases l with
  | mk a b =>
    cases b
    · rfl
    · rfl

/-- Word-length parity homomorphism `FreeGroup α →* Multiplicative (ZMod 2)`. -/
def freeGroupParity (α : Type*) : FreeGroup α →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)

@[simp] lemma freeGroupParity_of {α : Type*} (a : α) :
    freeGroupParity α (FreeGroup.of a) = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [freeGroupParity]

@[simp] lemma freeGroupParity_signedGen {α : Type*} (l : α × Bool) :
    freeGroupParity α (signedGen l) = Multiplicative.ofAdd (1 : ZMod 2) := by
  cases l with
  | mk a b =>
    cases b
    · simp only [signedGen_false, map_inv, freeGroupParity_of, ← ofAdd_neg]
      decide
    · simp

/-- The right Cayley graph of `FreeGroup α` over `Set.range FreeGroup.of`. -/
abbrev freeCayleyTree (α : Type*) : SimpleGraph (FreeGroup α) :=
  SimpleGraph.mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))

lemma freeCayleyTree_adj_iff {α : Type*} (u v : FreeGroup α) :
    (freeCayleyTree α).Adj u v ↔ ∃ l : α × Bool, v = u * signedGen l := by
  constructor
  · rintro ⟨_, ⟨s, ⟨a, rfl⟩, h⟩ | ⟨s, ⟨a, rfl⟩, h⟩⟩
    · exact ⟨(a, true), h.symm⟩
    · exact ⟨(a, false), by rw [← h, signedGen_false, mul_inv_cancel_right]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    have hne : u ≠ u * signedGen (a, b) := by
      intro h
      have h1 : signedGen (a, b) = 1 := mul_left_cancel (h.symm.trans (mul_one u).symm)
      have hp := congrArg (freeGroupParity α) h1
      simp only [freeGroupParity_signedGen, map_one] at hp
      exact absurd (congrArg Multiplicative.toAdd hp) (by decide)
    refine ⟨hne, ?_⟩
    cases b
    · right; exact ⟨FreeGroup.of a, ⟨a, rfl⟩, by simp [signedGen]⟩
    · left; exact ⟨FreeGroup.of a, ⟨a, rfl⟩, by simp [signedGen]⟩

/-- A **geometric square-complex datum** (BMW datum) on alphabets `A, B`:
a bijection `Φ : (A × Bool) × (B × Bool) ≃ (B × Bool) × (A × Bool)` representing the
relations `a * b = b' * a'` where `(b', a') = Φ (a, b)`, compatible with inversion on both sides. -/
structure BMWSquareComplex (A B : Type*) where
  /-- Rewrite rule `(a, b) ↦ (b', a')` for `a * b = b' * a'`. -/
  phi : (A × Bool) × (B × Bool) ≃ (B × Bool) × (A × Bool)
  /-- Left inversion: `a * b = b' * a' ⟹ a⁻¹ * b' = b * a'⁻¹`. -/
  inv_left : ∀ a b,
    phi (invLetter a, (phi (a, b)).1) = (b, invLetter (phi (a, b)).2)
  /-- Right inversion: `a * b = b' * a' ⟹ a' * b⁻¹ = b'⁻¹ * a`. -/
  inv_right : ∀ a b,
    phi ((phi (a, b)).2, invLetter b) = (invLetter (phi (a, b)).1, a)

namespace BMWSquareComplex

variable {A B : Type*} (D : BMWSquareComplex A B)

/-- Transposed BMW datum on `(B, A)`, representing `b * a = a' * b'` via `Φ⁻¹`. -/
def symm : BMWSquareComplex B A where
  phi := D.phi.symm
  inv_left b a := by
    rcases h : D.phi.symm (b, a) with ⟨a', b'⟩
    have hphi : D.phi (a', b') = (b, a) := by
      rw [← h, D.phi.apply_symm_apply]
    have hr := D.inv_right a' b'
    rw [hphi] at hr
    dsimp only at hr
    have := congrArg D.phi.symm hr
    simpa [Equiv.symm_apply_apply] using this.symm
  inv_right b a := by
    rcases h : D.phi.symm (b, a) with ⟨a', b'⟩
    have hphi : D.phi (a', b') = (b, a) := by
      rw [← h, D.phi.apply_symm_apply]
    have hl := D.inv_left a' b'
    rw [hphi] at hl
    dsimp only at hl
    have := congrArg D.phi.symm hl
    simpa [Equiv.symm_apply_apply] using this.symm

@[simp] lemma symm_phi : D.symm.phi = D.phi.symm := rfl

/-- Single-step vertical-past-horizontal rewrite: given `(b, a)`, returns `(a', b') = Φ⁻¹ (b, a)`
so that `b * a = a' * b'`. -/
def step (b : B × Bool) (a : A × Bool) : (A × Bool) × (B × Bool) :=
  D.phi.symm (b, a)

@[simp] lemma step_eq (b : B × Bool) (a : A × Bool) : D.step b a = D.phi.symm (b, a) := rfl

lemma phi_step (b : B × Bool) (a : A × Bool) :
    D.phi (D.step b a) = (b, a) :=
  D.phi.apply_symm_apply (b, a)

lemma step_phi (a : A × Bool) (b : B × Bool) :
    D.step (D.phi (a, b)).1 (D.phi (a, b)).2 = (a, b) :=
  D.phi.symm_apply_apply (a, b)

lemma step_inv_a (b : B × Bool) (a : A × Bool) :
    D.step (D.step b a).2 (invLetter a) = (invLetter (D.step b a).1, b) := by
  have h := D.inv_left (D.step b a).1 (D.step b a).2
  have hp : D.phi ((D.step b a).1, (D.step b a).2) = (b, a) := D.phi_step b a
  rw [hp] at h
  dsimp only at h
  have := congrArg D.phi.symm h
  simpa [step, Equiv.symm_apply_apply] using this.symm

lemma step_inv_b (b : B × Bool) (a : A × Bool) :
    D.step (invLetter b) (D.step b a).1 = (a, invLetter (D.step b a).2) := by
  have h := D.inv_right (D.step b a).1 (D.step b a).2
  have hp : D.phi ((D.step b a).1, (D.step b a).2) = (b, a) := D.phi_step b a
  rw [hp] at h
  dsimp only at h
  have := congrArg D.phi.symm h
  simpa [step, Equiv.symm_apply_apply] using this.symm

/-- Push a signed vertical letter `b` across a word `w : List (A × Bool)` on the right,
producing the transformed horizontal word and exit vertical letter. -/
def walkList (D : BMWSquareComplex A B) :
    (B × Bool) → List (A × Bool) → List (A × Bool) × (B × Bool)
  | b, [] => ([], b)
  | b, a :: w =>
    let p := D.step b a
    let r := walkList D p.2 w
    (p.1 :: r.1, r.2)

lemma walkList_append (b : B × Bool) (w₁ w₂ : List (A × Bool)) :
    D.walkList b (w₁ ++ w₂) =
      ((D.walkList b w₁).1 ++ (D.walkList (D.walkList b w₁).2 w₂).1,
       (D.walkList (D.walkList b w₁).2 w₂).2) := by
  induction w₁ generalizing b with
  | nil => simp [walkList]
  | cons a w ih =>
    simp only [List.cons_append, walkList, ih]

lemma walkList_red_step (b : B × Bool) {w₁ w₂ : List (A × Bool)}
    (h : FreeGroup.Red.Step w₁ w₂) :
    FreeGroup.mk (D.walkList b w₁).1 = FreeGroup.mk (D.walkList b w₂).1 ∧
      (D.walkList b w₁).2 = (D.walkList b w₂).2 := by
  cases h with
  | @not L₁ L₂ x s =>
    simp only [walkList_append, walkList]
    have hs : D.step (D.step (D.walkList b L₁).2 (x, s)).2 (x, !s) =
        (invLetter (D.step (D.walkList b L₁).2 (x, s)).1, (D.walkList b L₁).2) :=
      D.step_inv_a (D.walkList b L₁).2 (x, s)
    rw [hs]
    refine ⟨?_, rfl⟩
    have hstep : FreeGroup.Red.Step
        ((D.walkList b L₁).1 ++ (D.step (D.walkList b L₁).2 (x, s)).1 ::
          invLetter (D.step (D.walkList b L₁).2 (x, s)).1 ::
          (D.walkList (D.walkList b L₁).2 L₂).1)
        ((D.walkList b L₁).1 ++ (D.walkList (D.walkList b L₁).2 L₂).1) := by
      cases hp : D.step (D.walkList b L₁).2 (x, s) with
      | mk a' b' =>
        cases a' with
        | mk a₀ s₀ =>
          exact FreeGroup.Red.Step.not
    exact Quot.sound hstep

/-- Descended vertical-past-horizontal rewrite on `FreeGroup A`: `b * u = actB b u * cocB b u`. -/
def walk (b : B × Bool) : FreeGroup A → FreeGroup A × (B × Bool) :=
  Quot.lift (fun w ↦ (FreeGroup.mk (D.walkList b w).1, (D.walkList b w).2)) fun _ _ h ↦ by
    have ⟨h1, h2⟩ := D.walkList_red_step b h
    exact Prod.ext h1 h2

/-- Horizontal vertex image of `u ∈ FreeGroup A` under a signed vertical letter `b`. -/
def actB (b : B × Bool) (u : FreeGroup A) : FreeGroup A := (D.walk b u).1

/-- Exit vertical letter after pushing `b` past `u ∈ FreeGroup A`. -/
def cocB (b : B × Bool) (u : FreeGroup A) : B × Bool := (D.walk b u).2

@[simp] lemma walk_one (b : B × Bool) : D.walk b 1 = (1, b) := rfl

@[simp] lemma actB_one (b : B × Bool) : D.actB b 1 = 1 := rfl

@[simp] lemma cocB_one (b : B × Bool) : D.cocB b 1 = b := rfl

lemma walk_mk (b : B × Bool) (w : List (A × Bool)) :
    D.walk b (FreeGroup.mk w) = (FreeGroup.mk (D.walkList b w).1, (D.walkList b w).2) := rfl

lemma walk_signedGen (b : B × Bool) (a : A × Bool) :
    D.walk b (signedGen a) = (signedGen (D.step b a).1, (D.step b a).2) := by
  rw [signedGen_eq_mk, walk_mk]
  simp [walkList, signedGen_eq_mk]

lemma actB_signedGen (b : B × Bool) (a : A × Bool) :
    D.actB b (signedGen a) = signedGen (D.step b a).1 := by
  simp [actB, walk_signedGen]

lemma cocB_signedGen (b : B × Bool) (a : A × Bool) :
    D.cocB b (signedGen a) = (D.step b a).2 := by
  simp [cocB, walk_signedGen]

lemma walk_mul (b : B × Bool) (u₁ u₂ : FreeGroup A) :
    D.walk b (u₁ * u₂) =
      (D.actB b u₁ * D.actB (D.cocB b u₁) u₂, D.cocB (D.cocB b u₁) u₂) := by
  induction u₁ using Quot.ind with
  | _ w₁ =>
    induction u₂ using Quot.ind with
    | _ w₂ =>
      change D.walk b (FreeGroup.mk (w₁ ++ w₂)) = _
      simp only [walk_mk, actB, cocB, walkList_append]
      rfl

lemma actB_mul (b : B × Bool) (u₁ u₂ : FreeGroup A) :
    D.actB b (u₁ * u₂) = D.actB b u₁ * D.actB (D.cocB b u₁) u₂ := by
  simp [actB, walk_mul]

lemma cocB_mul (b : B × Bool) (u₁ u₂ : FreeGroup A) :
    D.cocB b (u₁ * u₂) = D.cocB (D.cocB b u₁) u₂ := by
  simp [cocB, walk_mul]

lemma walkList_inv_b (b : B × Bool) (w : List (A × Bool)) :
    D.walkList (invLetter b) (D.walkList b w).1 = (w, invLetter (D.walkList b w).2) := by
  induction w generalizing b with
  | nil => simp [walkList]
  | cons a w ih =>
    simp only [walkList]
    rw [D.step_inv_b b a]
    simp only [ih]

lemma walk_inv_b (b : B × Bool) (u : FreeGroup A) :
    D.walk (invLetter b) (D.actB b u) = (u, invLetter (D.cocB b u)) := by
  induction u using Quot.ind with
  | _ w =>
    change D.walk (invLetter b) (FreeGroup.mk (D.walkList b w).1) =
      (FreeGroup.mk w, invLetter (D.walkList b w).2)
    rw [walk_mk, walkList_inv_b]

@[simp] lemma actB_inv_actB (b : B × Bool) (u : FreeGroup A) :
    D.actB (invLetter b) (D.actB b u) = u := by
  rw [actB, walk_inv_b]

@[simp] lemma cocB_inv_actB (b : B × Bool) (u : FreeGroup A) :
    D.cocB (invLetter b) (D.actB b u) = invLetter (D.cocB b u) := by
  rw [cocB, walk_inv_b]

/-- Left action of a signed horizontal letter `a` on `FreeGroup A × FreeGroup B`. -/
def genA (_D : BMWSquareComplex A B) (a : A × Bool) : Equiv.Perm (FreeGroup A × FreeGroup B) where
  toFun p := (signedGen a * p.1, p.2)
  invFun p := ((signedGen a)⁻¹ * p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Left action of a signed vertical letter `b` on `FreeGroup A × FreeGroup B`. -/
def genB (D : BMWSquareComplex A B) (b : B × Bool) : Equiv.Perm (FreeGroup A × FreeGroup B) where
  toFun p := (D.actB b p.1, signedGen (D.cocB b p.1) * p.2)
  invFun p := (D.actB (invLetter b) p.1, signedGen (D.cocB (invLetter b) p.1) * p.2)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv p := by
    ext
    · have := D.actB_inv_actB (invLetter b) p.1
      simpa using this
    · have h2 : D.cocB b (D.actB (invLetter b) p.1) = invLetter (D.cocB (invLetter b) p.1) := by
        simpa using D.cocB_inv_actB (invLetter b) p.1
      simp [h2]

lemma genA_invLetter (a : A × Bool) : D.genA (invLetter a) = (D.genA a)⁻¹ := by
  ext p <;> simp [genA]

lemma genB_invLetter (b : B × Bool) : D.genB (invLetter b) = (D.genB b)⁻¹ := by
  ext p <;> simp [genB]

/-- Fundamental square relation inside `Equiv.Perm (FreeGroup A × FreeGroup B)`:
if `Φ (a, b) = (b', a')`, then `genA a * genB b = genB b' * genA a'`. -/
lemma genA_mul_genB (a : A × Bool) (b : B × Bool) :
    D.genA a * D.genB b = D.genB (D.phi (a, b)).1 * D.genA (D.phi (a, b)).2 := by
  ext ⟨u, v⟩
  · change signedGen a * D.actB b u =
      D.actB (D.phi (a, b)).1 (signedGen (D.phi (a, b)).2 * u)
    rw [D.actB_mul, D.actB_signedGen, D.cocB_signedGen, D.step_phi]
  · change signedGen (D.cocB b u) * v =
      signedGen (D.cocB (D.phi (a, b)).1 (signedGen (D.phi (a, b)).2 * u)) * v
    rw [D.cocB_mul, D.cocB_signedGen, D.step_phi]

lemma genB_mul_genA (b : B × Bool) (a : A × Bool) :
    D.genB b * D.genA a = D.genA (D.step b a).1 * D.genB (D.step b a).2 := by
  have h := D.genA_mul_genB (D.step b a).1 (D.step b a).2
  rw [D.phi_step] at h
  exact h.symm

/-- Free-group homomorphism `FreeGroup A →* Equiv.Perm (FreeGroup A × FreeGroup B)`. -/
def embedA (D : BMWSquareComplex A B) : FreeGroup A →* Equiv.Perm (FreeGroup A × FreeGroup B) :=
  FreeGroup.lift fun a ↦ D.genA (a, true)

/-- Free-group homomorphism `FreeGroup B →* Equiv.Perm (FreeGroup A × FreeGroup B)`. -/
def embedB (D : BMWSquareComplex A B) : FreeGroup B →* Equiv.Perm (FreeGroup A × FreeGroup B) :=
  FreeGroup.lift fun b ↦ D.genB (b, true)

lemma embedA_signedGen (a : A × Bool) : D.embedA (signedGen a) = D.genA a := by
  cases a with
  | mk x s =>
    cases s
    · simp [embedA, signedGen, ← D.genA_invLetter, invLetter]
    · simp [embedA, signedGen]

lemma embedB_signedGen (b : B × Bool) : D.embedB (signedGen b) = D.genB b := by
  cases b with
  | mk y s =>
    cases s
    · simp [embedB, signedGen, ← D.genB_invLetter, invLetter]
    · simp [embedB, signedGen]

lemma embedA_apply (u : FreeGroup A) (p : FreeGroup A × FreeGroup B) :
    D.embedA u p = (u * p.1, p.2) := by
  induction u using FreeGroup.induction_on generalizing p with
  | one => simp
  | of a => simp [embedA, genA]
  | inv_of a _ =>
    change (D.genA (a, true))⁻¹ p = ((FreeGroup.of a)⁻¹ * p.1, p.2)
    simp [genA]
  | mul u₁ u₂ ih₁ ih₂ =>
    simp [map_mul, Equiv.Perm.mul_apply, ih₂, ih₁, mul_assoc]

lemma embedB_apply_one_left (v : FreeGroup B) (v₀ : FreeGroup B) :
    D.embedB v (1, v₀) = (1, v * v₀) := by
  induction v using FreeGroup.induction_on generalizing v₀ with
  | one => simp
  | of b => simp [embedB, genB]
  | inv_of b _ =>
    change (D.genB (b, true))⁻¹ (1, v₀) = (1, (FreeGroup.of b)⁻¹ * v₀)
    simp [genB]
  | mul v₁ v₂ ih₁ ih₂ =>
    simp [map_mul, Equiv.Perm.mul_apply, ih₂, ih₁, mul_assoc]

lemma genB_mul_embedA (b : B × Bool) (u : FreeGroup A) :
    D.genB b * D.embedA u = D.embedA (D.actB b u) * D.genB (D.cocB b u) := by
  induction u using FreeGroup.induction_on generalizing b with
  | one => simp
  | of a =>
    change D.genB b * D.embedA (signedGen (a, true)) =
      D.embedA (D.actB b (signedGen (a, true))) * D.genB (D.cocB b (signedGen (a, true)))
    rw [D.embedA_signedGen, D.actB_signedGen, D.cocB_signedGen, D.embedA_signedGen]
    exact D.genB_mul_genA b (a, true)
  | inv_of a _ =>
    have hinv : (FreeGroup.of a)⁻¹ = signedGen (a, false) := rfl
    rw [hinv, D.embedA_signedGen, D.actB_signedGen, D.cocB_signedGen, D.embedA_signedGen]
    exact D.genB_mul_genA b (a, false)
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [map_mul, ← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc, ← map_mul,
      ← D.actB_mul, ← D.cocB_mul]

/-- The **BMW group** (matched pair `F_A ⋈ F_B`) associated to `D`, realized as the subgroup of
`Equiv.Perm (FreeGroup A × FreeGroup B)` generated by `embedA` and `embedB`. -/
def groupSubgroup (D : BMWSquareComplex A B) : Subgroup (Equiv.Perm (FreeGroup A × FreeGroup B)) :=
  D.embedA.range ⊔ D.embedB.range

end BMWSquareComplex

/-- The Burger--Mozes--Wise group `BMWGroup D` associated to a square-complex datum `D`. -/
abbrev BMWGroup {A B : Type*} (D : BMWSquareComplex A B) : Type _ := D.groupSubgroup

namespace BMWGroup

variable {A B : Type*} {D : BMWSquareComplex A B}

/-- Canonical inclusion `FreeGroup A →* BMWGroup D`. -/
def inl (D : BMWSquareComplex A B) : FreeGroup A →* BMWGroup D :=
  D.embedA.codRestrict D.groupSubgroup fun u ↦ Subgroup.mem_sup_left ⟨u, rfl⟩

/-- Canonical inclusion `FreeGroup B →* BMWGroup D`. -/
def inr (D : BMWSquareComplex A B) : FreeGroup B →* BMWGroup D :=
  D.embedB.codRestrict D.groupSubgroup fun v ↦ Subgroup.mem_sup_right ⟨v, rfl⟩

@[simp] lemma coe_inl (u : FreeGroup A) : (inl D u : Equiv.Perm _) = D.embedA u := rfl

@[simp] lemma coe_inr (v : FreeGroup B) : (inr D v : Equiv.Perm _) = D.embedB v := rfl

lemma inl_mul_inr_apply_one (u : FreeGroup A) (v : FreeGroup B) :
    (inl D u * inr D v : BMWGroup D).1 (1, 1) = (u, v) := by
  change D.embedA u (D.embedB v (1, 1)) = (u, v)
  rw [D.embedB_apply_one_left, D.embedA_apply, mul_one, mul_one]

/-- Every element of `BMWGroup D` has a unique normal form `inl u * inr v`. -/
lemma eq_inl_mul_inr (g : BMWGroup D) :
    g = inl D (g.1 (1, 1)).1 * inr D (g.1 (1, 1)).2 := by
  suffices h : ∃ u v, g = inl D u * inr D v by
    rcases h with ⟨u, v, rfl⟩
    rw [inl_mul_inr_apply_one]
  -- Prove membership in `{g | ∃ u v, g = embedA u * embedB v}` by subgroup closure induction
  let S : Set (Equiv.Perm (FreeGroup A × FreeGroup B)) :=
    {x | ∃ u v, x = D.embedA u * D.embedB v}
  have hS_genB : ∀ (b : B × Bool) (x : Equiv.Perm _), x ∈ S → D.genB b * x ∈ S := by
    rintro b _ ⟨u, v, rfl⟩
    refine ⟨D.actB b u, signedGen (D.cocB b u) * v, ?_⟩
    rw [← mul_assoc, D.genB_mul_embedA, mul_assoc, ← D.embedB_signedGen, ← map_mul]
  have hS_embedB : ∀ (v₀ : FreeGroup B) (x : Equiv.Perm _), x ∈ S → D.embedB v₀ * x ∈ S := by
    intro v₀ x hx
    induction v₀ using FreeGroup.induction_on generalizing x with
    | one => simpa using hx
    | of b =>
      simpa [BMWSquareComplex.embedB] using hS_genB (b, true) x hx
    | inv_of b _ =>
      have : (D.embedB (FreeGroup.of b))⁻¹ = D.genB (b, false) := by
        simpa [BMWSquareComplex.embedB, invLetter] using (D.genB_invLetter (b, true)).symm
      rw [map_inv, this]
      exact hS_genB (b, false) x hx
    | mul v₁ v₂ ih₁ ih₂ =>
      rw [map_mul, mul_assoc]
      exact ih₁ _ (ih₂ _ hx)
  have hS_embedA : ∀ (u₀ : FreeGroup A) (x : Equiv.Perm _), x ∈ S → D.embedA u₀ * x ∈ S := by
    rintro u₀ _ ⟨u, v, rfl⟩
    exact ⟨u₀ * u, v, by rw [map_mul, mul_assoc]⟩
  have hS_mul : ∀ {x y}, x ∈ S → y ∈ S → x * y ∈ S := by
    rintro _ y ⟨u₁, v₁, rfl⟩ hy
    rw [mul_assoc]
    exact hS_embedA u₁ _ (hS_embedB v₁ _ hy)
  have hS_inv : ∀ {x}, x ∈ S → x⁻¹ ∈ S := by
    rintro _ ⟨u, v, rfl⟩
    rw [mul_inv_rev, ← map_inv, ← map_inv]
    exact hS_embedB v⁻¹ _ ⟨u⁻¹, 1, by simp⟩
  have hSub : D.groupSubgroup ≤ Subgroup.mk (Submonoid.mk (Subsemigroup.mk S hS_mul)
      ⟨1, 1, by simp⟩) hS_inv := by
    refine sup_le ?_ ?_
    · rintro _ ⟨u, rfl⟩; exact ⟨u, 1, by simp⟩
    · rintro _ ⟨v, rfl⟩; exact ⟨1, v, by simp⟩
  rcases hSub g.2 with ⟨u, v, huv⟩
  exact ⟨u, v, Subtype.ext huv⟩

/-- Normal-form equivalence `BMWGroup D ≃ FreeGroup A × FreeGroup B`. -/
def normalFormEquiv (D : BMWSquareComplex A B) : BMWGroup D ≃ FreeGroup A × FreeGroup B where
  toFun g := g.1 (1, 1)
  invFun p := inl D p.1 * inr D p.2
  left_inv g := (eq_inl_mul_inr g).symm
  right_inv p := inl_mul_inr_apply_one p.1 p.2

lemma inl_injective : Function.Injective (inl D) := by
  intro u₁ u₂ h
  have := congrArg (fun g : BMWGroup D ↦ (g.1 (1, 1)).1) h
  simpa [inl_mul_inr_apply_one, BMWSquareComplex.embedA_apply] using this

lemma inr_injective : Function.Injective (inr D) := by
  intro v₁ v₂ h
  have := congrArg (fun g : BMWGroup D ↦ (g.1 (1, 1)).2) h
  simpa [BMWSquareComplex.embedB_apply_one_left] using this

lemma inl_signedGen_mul_inr_signedGen (a : A × Bool) (b : B × Bool) :
    inl D (signedGen a) * inr D (signedGen b) =
      inr D (signedGen (D.phi (a, b)).1) * inl D (signedGen (D.phi (a, b)).2) := by
  apply Subtype.ext
  change D.embedA (signedGen a) * D.embedB (signedGen b) =
    D.embedB (signedGen (D.phi (a, b)).1) * D.embedA (signedGen (D.phi (a, b)).2)
  simp only [BMWSquareComplex.embedA_signedGen, BMWSquareComplex.embedB_signedGen]
  exact D.genA_mul_genB a b

lemma inr_signedGen_mul_inl (b : B × Bool) (u : FreeGroup A) :
    inr D (signedGen b) * inl D u =
      inl D (D.actB b u) * inr D (signedGen (D.cocB b u)) := by
  apply Subtype.ext
  change D.embedB (signedGen b) * D.embedA u =
    D.embedA (D.actB b u) * D.embedB (signedGen (D.cocB b u))
  simp only [BMWSquareComplex.embedB_signedGen]
  exact D.genB_mul_embedA b u

/-- Universal property of `BMWGroup D`: any pair of homomorphisms on `FreeGroup A` and
`FreeGroup B` respecting the square relations `Φ` glues uniquely to `BMWGroup D →* Q`. -/
def lift {Q : Type*} [Group Q] (fA : A → Q) (fB : B → Q)
    (hrel : ∀ (a : A × Bool) (b : B × Bool),
      FreeGroup.lift fA (signedGen a) * FreeGroup.lift fB (signedGen b) =
      FreeGroup.lift fB (signedGen (D.phi (a, b)).1) *
        FreeGroup.lift fA (signedGen (D.phi (a, b)).2)) :
    BMWGroup D →* Q := by
  let ψA := FreeGroup.lift fA
  let ψB := FreeGroup.lift fB
  have hstep : ∀ (b : B × Bool) (a : A × Bool),
      ψB (signedGen b) * ψA (signedGen a) =
        ψA (signedGen (D.step b a).1) * ψB (signedGen (D.step b a).2) := by
    intro b a
    have h := hrel (D.step b a).1 (D.step b a).2
    rw [D.phi_step] at h
    exact h.symm
  have hpushB : ∀ (b : B × Bool) (u : FreeGroup A),
      ψB (signedGen b) * ψA u = ψA (D.actB b u) * ψB (signedGen (D.cocB b u)) := by
    intro b u
    induction u using FreeGroup.induction_on generalizing b with
    | one => simp
    | of a =>
      change ψB (signedGen b) * ψA (signedGen (a, true)) =
        ψA (D.actB b (signedGen (a, true))) * ψB (signedGen (D.cocB b (signedGen (a, true))))
      rw [D.actB_signedGen, D.cocB_signedGen]
      exact hstep b (a, true)
    | inv_of a _ =>
      have hinv : (FreeGroup.of a)⁻¹ = signedGen (a, false) := rfl
      rw [hinv, D.actB_signedGen, D.cocB_signedGen]
      exact hstep b (a, false)
    | mul u₁ u₂ ih₁ ih₂ =>
      rw [map_mul, ← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc, ← map_mul,
        ← D.actB_mul, ← D.cocB_mul]
  have hpush : ∀ (v : FreeGroup B) (u : FreeGroup A),
      ψB v * ψA u =
        ψA ((inr D v * inl D u).1 (1, 1)).1 * ψB ((inr D v * inl D u).1 (1, 1)).2 := by
    intro v u
    induction v using FreeGroup.induction_on generalizing u with
    | one =>
      have h1 : (inr D 1 * inl D u).1 (1, 1) = (u, 1) := by
        simpa using inl_mul_inr_apply_one (D := D) u 1
      rw [h1]
      simp
    | of b =>
      have heq : inr D (FreeGroup.of b) * inl D u =
          inl D (D.actB (b, true) u) * inr D (signedGen (D.cocB (b, true) u)) :=
        inr_signedGen_mul_inl (b, true) u
      rw [heq, inl_mul_inr_apply_one]
      exact hpushB (b, true) u
    | inv_of b _ =>
      have heq : inr D (FreeGroup.of b)⁻¹ * inl D u =
          inl D (D.actB (b, false) u) * inr D (signedGen (D.cocB (b, false) u)) :=
        inr_signedGen_mul_inl (b, false) u
      rw [heq, inl_mul_inr_apply_one]
      exact hpushB (b, false) u
    | mul v₁ v₂ ih₁ ih₂ =>
      rw [map_mul, mul_assoc, ih₂]
      set p := (inr D v₂ * inl D u).1 (1, 1) with hp
      have heq₂ : inr D v₂ * inl D u = inl D p.1 * inr D p.2 := eq_inl_mul_inr _
      rw [← mul_assoc, ih₁ p.1]
      set q := (inr D v₁ * inl D p.1).1 (1, 1) with hq
      have heq₁ : inr D v₁ * inl D p.1 = inl D q.1 * inr D q.2 := eq_inl_mul_inr _
      have htot : inr D (v₁ * v₂) * inl D u = inl D q.1 * inr D (q.2 * p.2) := by
        rw [map_mul, mul_assoc, heq₂, ← mul_assoc, heq₁, mul_assoc, ← map_mul]
      rw [htot, inl_mul_inr_apply_one, mul_assoc, ← map_mul]
  refine
    { toFun := fun g ↦ ψA (g.1 (1, 1)).1 * ψB (g.1 (1, 1)).2
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ ?_ }
  set p₁ := g₁.1 (1, 1)
  set p₂ := g₂.1 (1, 1)
  have hg₁ : g₁ = inl D p₁.1 * inr D p₁.2 := eq_inl_mul_inr g₁
  have hg₂ : g₂ = inl D p₂.1 * inr D p₂.2 := eq_inl_mul_inr g₂
  set q := (inr D p₁.2 * inl D p₂.1).1 (1, 1)
  have hq : inr D p₁.2 * inl D p₂.1 = inl D q.1 * inr D q.2 := eq_inl_mul_inr _
  have hprod : g₁ * g₂ = inl D (p₁.1 * q.1) * inr D (q.2 * p₂.2) := by
    calc g₁ * g₂ = inl D p₁.1 * (inr D p₁.2 * inl D p₂.1) * inr D p₂.2 := by
          rw [hg₁, hg₂]; group
      _ = inl D p₁.1 * (inl D q.1 * inr D q.2) * inr D p₂.2 := by rw [hq]
      _ = inl D (p₁.1 * q.1) * inr D (q.2 * p₂.2) := by
          simp only [map_mul, mul_assoc]
  rw [hprod, inl_mul_inr_apply_one, map_mul, map_mul, mul_assoc, ← mul_assoc (ψA q.1),
    ← hpush p₁.2 p₂.1]
  group

@[simp] lemma lift_inl {Q : Type*} [Group Q] (fA : A → Q) (fB : B → Q) (hrel) (u : FreeGroup A) :
    lift (D := D) fA fB hrel (inl D u) = FreeGroup.lift fA u := by
  change FreeGroup.lift fA ((inl D u).1 (1, 1)).1 *
      FreeGroup.lift fB ((inl D u).1 (1, 1)).2 = FreeGroup.lift fA u
  have h1 : (inl D u).1 (1, 1) = (u, 1) := by simpa using inl_mul_inr_apply_one (D := D) u 1
  rw [h1]
  simp

@[simp] lemma lift_inr {Q : Type*} [Group Q] (fA : A → Q) (fB : B → Q) (hrel) (v : FreeGroup B) :
    lift (D := D) fA fB hrel (inr D v) = FreeGroup.lift fB v := by
  change FreeGroup.lift fA ((inr D v).1 (1, 1)).1 *
      FreeGroup.lift fB ((inr D v).1 (1, 1)).2 = FreeGroup.lift fB v
  have h1 : (inr D v).1 (1, 1) = (1, v) := by simpa using inl_mul_inr_apply_one (D := D) 1 v
  rw [h1]
  simp

/-- Forward homomorphism `BMWGroup D →* BMWGroup D.symm` swapping factors. -/
def symmHom (D : BMWSquareComplex A B) : BMWGroup D →* BMWGroup D.symm :=
  lift (fun a ↦ inr D.symm (FreeGroup.of a)) (fun b ↦ inl D.symm (FreeGroup.of b))
    fun a b ↦ by
      have ha : FreeGroup.lift (fun a ↦ inr D.symm (FreeGroup.of a)) (signedGen a) =
          inr D.symm (signedGen a) := by
        cases a with | mk x s => cases s <;> simp [signedGen]
      have hb : FreeGroup.lift (fun b ↦ inl D.symm (FreeGroup.of b)) (signedGen b) =
          inl D.symm (signedGen b) := by
        cases b with | mk y s => cases s <;> simp [signedGen]
      have ha' : FreeGroup.lift (fun a ↦ inr D.symm (FreeGroup.of a))
          (signedGen (D.phi (a, b)).2) = inr D.symm (signedGen (D.phi (a, b)).2) := by
        cases (D.phi (a, b)).2 with | mk x s => cases s <;> simp [signedGen]
      have hb' : FreeGroup.lift (fun b ↦ inl D.symm (FreeGroup.of b))
          (signedGen (D.phi (a, b)).1) = inl D.symm (signedGen (D.phi (a, b)).1) := by
        cases (D.phi (a, b)).1 with | mk y s => cases s <;> simp [signedGen]
      rw [ha, hb, ha', hb']
      have h := inl_signedGen_mul_inr_signedGen (D := D.symm) (D.phi (a, b)).1 (D.phi (a, b)).2
      have hsym : D.symm.phi ((D.phi (a, b)).1, (D.phi (a, b)).2) = (a, b) :=
        D.phi.symm_apply_apply (a, b)
      rw [hsym] at h
      exact h.symm

@[simp] lemma symmHom_inl (u : FreeGroup A) : symmHom D (inl D u) = inr D.symm u := by
  rw [symmHom, lift_inl]
  induction u using FreeGroup.induction_on with
  | one => simp
  | of a => simp
  | inv_of a _ => simp
  | mul x y hx hy => simp [map_mul, hx, hy]

@[simp] lemma symmHom_inr (v : FreeGroup B) : symmHom D (inr D v) = inl D.symm v := by
  rw [symmHom, lift_inr]
  induction v using FreeGroup.induction_on with
  | one => simp
  | of b => simp
  | inv_of b _ => simp
  | mul x y hx hy => simp [map_mul, hx, hy]

/-- Backward homomorphism `BMWGroup D.symm →* BMWGroup D` swapping factors back. -/
def symmInvHom (D : BMWSquareComplex A B) : BMWGroup D.symm →* BMWGroup D :=
  lift (fun b ↦ inr D (FreeGroup.of b)) (fun a ↦ inl D (FreeGroup.of a))
    fun b a ↦ by
      have hb : FreeGroup.lift (fun b ↦ inr D (FreeGroup.of b)) (signedGen b) =
          inr D (signedGen b) := by
        cases b with | mk y s => cases s <;> simp [signedGen]
      have ha : FreeGroup.lift (fun a ↦ inl D (FreeGroup.of a)) (signedGen a) =
          inl D (signedGen a) := by
        cases a with | mk x s => cases s <;> simp [signedGen]
      have hb' : FreeGroup.lift (fun b ↦ inr D (FreeGroup.of b))
          (signedGen (D.symm.phi (b, a)).2) = inr D (signedGen (D.symm.phi (b, a)).2) := by
        cases (D.symm.phi (b, a)).2 with | mk y s => cases s <;> simp [signedGen]
      have ha' : FreeGroup.lift (fun a ↦ inl D (FreeGroup.of a))
          (signedGen (D.symm.phi (b, a)).1) = inl D (signedGen (D.symm.phi (b, a)).1) := by
        cases (D.symm.phi (b, a)).1 with | mk x s => cases s <;> simp [signedGen]
      rw [hb, ha, hb', ha']
      have h := inl_signedGen_mul_inr_signedGen (D := D)
        (D.symm.phi (b, a)).1 (D.symm.phi (b, a)).2
      have hsym : D.phi ((D.symm.phi (b, a)).1, (D.symm.phi (b, a)).2) = (b, a) :=
        D.phi.apply_symm_apply (b, a)
      rw [hsym] at h
      exact h.symm

@[simp] lemma symmInvHom_inl (v : FreeGroup B) : symmInvHom D (inl D.symm v) = inr D v := by
  rw [symmInvHom, lift_inl]
  induction v using FreeGroup.induction_on with
  | one => simp
  | of b => simp
  | inv_of b _ => simp
  | mul x y hx hy => simp [map_mul, hx, hy]

@[simp] lemma symmInvHom_inr (u : FreeGroup A) : symmInvHom D (inr D.symm u) = inl D u := by
  rw [symmInvHom, lift_inr]
  induction u using FreeGroup.induction_on with
  | one => simp
  | of a => simp
  | inv_of a _ => simp
  | mul x y hx hy => simp [map_mul, hx, hy]

/-- Canonical isomorphism `BMWGroup D ≃* BMWGroup D.symm` swapping the horizontal and
vertical free-group factors. -/
def symmEquiv (D : BMWSquareComplex A B) : BMWGroup D ≃* BMWGroup D.symm where
  toFun := symmHom D
  invFun := symmInvHom D
  left_inv g := by
    rw [eq_inl_mul_inr g]
    simp [map_mul]
  right_inv g := by
    rw [eq_inl_mul_inr g]
    simp [map_mul]
  map_mul' := map_mul (symmHom D)

@[simp] lemma symmEquiv_inl (u : FreeGroup A) :
    symmEquiv D (inl D u) = inr D.symm u := symmHom_inl u

@[simp] lemma symmEquiv_inr (v : FreeGroup B) :
    symmEquiv D (inr D v) = inl D.symm v := symmHom_inr v

/-! ### 2. Free Vertex-Transitive Action on `T_A × T_B` and Parity Subgroup `evenSubgroup` -/

/-- First coordinate of `g (u, v)` is independent of `v`. -/
lemma fst_apply_indep (g : BMWGroup D) (u : FreeGroup A) (v₁ v₂ : FreeGroup B) :
    (g.1 (u, v₁)).1 = (g.1 (u, v₂)).1 := by
  have hB : ∀ (v₀ : FreeGroup B) (u : FreeGroup A) (v₁ v₂ : FreeGroup B),
      (D.embedB v₀ (u, v₁)).1 = (D.embedB v₀ (u, v₂)).1 := by
    intro v₀
    induction v₀ using FreeGroup.induction_on with
    | one => intro u v₁ v₂; rfl
    | of b => intro u v₁ v₂; simp [BMWSquareComplex.embedB, BMWSquareComplex.genB]
    | inv_of b _ =>
      intro u v₁ v₂
      change ((D.genB (b, true))⁻¹ (u, v₁)).1 = ((D.genB (b, true))⁻¹ (u, v₂)).1
      simp [BMWSquareComplex.genB]
    | mul w₁ w₂ ih₁ ih₂ =>
      intro u v₁ v₂
      simp only [map_mul, Equiv.Perm.mul_apply]
      have h2 := ih₂ u v₁ v₂
      have h1 := ih₁ (D.embedB w₂ (u, v₁)).1 (D.embedB w₂ (u, v₁)).2 (D.embedB w₂ (u, v₂)).2
      have hp₁ : D.embedB w₂ (u, v₁) = ((D.embedB w₂ (u, v₁)).1, (D.embedB w₂ (u, v₁)).2) := rfl
      have hp₂ : D.embedB w₂ (u, v₂) = ((D.embedB w₂ (u, v₁)).1, (D.embedB w₂ (u, v₂)).2) :=
        Prod.ext h2.symm rfl
      rw [hp₁, hp₂]
      exact h1
  rw [eq_inl_mul_inr g]
  change (D.embedA (g.1 (1, 1)).1 (D.embedB (g.1 (1, 1)).2 (u, v₁))).1 =
    (D.embedA (g.1 (1, 1)).1 (D.embedB (g.1 (1, 1)).2 (u, v₂))).1
  simp only [BMWSquareComplex.embedA_apply]
  exact congrArg _ (hB (g.1 (1, 1)).2 u v₁ v₂)

/-- First projection of `BMWGroup D` into `Equiv.Perm (FreeGroup A)`. -/
def pr₁Perm (D : BMWSquareComplex A B) : BMWGroup D →* Equiv.Perm (FreeGroup A) where
  toFun g :=
    { toFun := fun u ↦ (g.1 (u, 1)).1
      invFun := fun u ↦ (g⁻¹.1 (u, 1)).1
      left_inv := fun u ↦ by
        dsimp only
        have h := fst_apply_indep g⁻¹ (g.1 (u, 1)).1 1 (g.1 (u, 1)).2
        rw [h]
        change ((g⁻¹ * g).1 (u, 1)).1 = u
        simp
      right_inv := fun u ↦ by
        dsimp only
        have h := fst_apply_indep g (g⁻¹.1 (u, 1)).1 1 (g⁻¹.1 (u, 1)).2
        rw [h]
        change ((g * g⁻¹).1 (u, 1)).1 = u
        simp }
  map_one' := by ext u; rfl
  map_mul' g₁ g₂ := by
    apply Equiv.ext
    intro u
    change (g₁.1 (g₂.1 (u, 1))).1 = (g₁.1 ((g₂.1 (u, 1)).1, 1)).1
    exact (fst_apply_indep g₁ (g₂.1 (u, 1)).1 1 (g₂.1 (u, 1)).2).symm

lemma pr₁Perm_inl (u₀ u : FreeGroup A) : pr₁Perm D (inl D u₀) u = u₀ * u := by
  change (D.embedA u₀ (u, 1)).1 = u₀ * u
  simp [BMWSquareComplex.embedA_apply]

lemma pr₁Perm_inr_signedGen (b : B × Bool) (u : FreeGroup A) :
    pr₁Perm D (inr D (signedGen b)) u = D.actB b u := by
  change (D.embedB (signedGen b) (u, 1)).1 = D.actB b u
  rw [D.embedB_signedGen]
  rfl

lemma pr₁Perm_adj (g : BMWGroup D) {u v : FreeGroup A}
    (h : (freeCayleyTree A).Adj u v) :
    (freeCayleyTree A).Adj (pr₁Perm D g u) (pr₁Perm D g v) := by
  have hB : ∀ (v₀ : FreeGroup B) {u v : FreeGroup A},
      (freeCayleyTree A).Adj u v →
      (freeCayleyTree A).Adj (pr₁Perm D (inr D v₀) u) (pr₁Perm D (inr D v₀) v) := by
    intro v₀
    induction v₀ using FreeGroup.induction_on with
    | one => intro u v huv; simpa using huv
    | of b =>
      intro u v huv
      rw [freeCayleyTree_adj_iff] at huv ⊢
      rcases huv with ⟨l, rfl⟩
      have h1 : pr₁Perm D (inr D (FreeGroup.of b)) u = D.actB (b, true) u :=
        pr₁Perm_inr_signedGen (b, true) u
      have h2 : pr₁Perm D (inr D (FreeGroup.of b)) (u * signedGen l) =
          D.actB (b, true) (u * signedGen l) :=
        pr₁Perm_inr_signedGen (b, true) (u * signedGen l)
      rw [h1, h2, D.actB_mul, D.actB_signedGen]
      exact ⟨(D.step (D.cocB (b, true) u) l).1, rfl⟩
    | inv_of b _ =>
      intro u v huv
      rw [freeCayleyTree_adj_iff] at huv ⊢
      rcases huv with ⟨l, rfl⟩
      have h1 : pr₁Perm D (inr D (FreeGroup.of b)⁻¹) u = D.actB (b, false) u :=
        pr₁Perm_inr_signedGen (b, false) u
      have h2 : pr₁Perm D (inr D (FreeGroup.of b)⁻¹) (u * signedGen l) =
          D.actB (b, false) (u * signedGen l) :=
        pr₁Perm_inr_signedGen (b, false) (u * signedGen l)
      rw [h1, h2, D.actB_mul, D.actB_signedGen]
      exact ⟨(D.step (D.cocB (b, false) u) l).1, rfl⟩
    | mul w₁ w₂ ih₁ ih₂ =>
      intro u v huv
      rw [map_mul, map_mul]
      exact ih₁ (ih₂ huv)
  rw [eq_inl_mul_inr g, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    pr₁Perm_inl, pr₁Perm_inl]
  have h2 := hB (g.1 (1, 1)).2 h
  rw [freeCayleyTree_adj_iff] at h2 ⊢
  rcases h2 with ⟨l, hl⟩
  exact ⟨l, by rw [hl, mul_assoc]⟩

/-- Canonical tree-automorphism projection
`pr₁ : BMWGroup D →* (freeCayleyTree A ≃g freeCayleyTree A)`. -/
def pr₁ (D : BMWSquareComplex A B) : BMWGroup D →* (freeCayleyTree A ≃g freeCayleyTree A) where
  toFun g :=
    { toEquiv := pr₁Perm D g
      map_rel_iff' := fun {u v} ↦
        ⟨fun h ↦ by
          have h' := pr₁Perm_adj g⁻¹ h
          simpa using h',
         fun h ↦ pr₁Perm_adj g h⟩ }
  map_one' := by
    ext u
    change pr₁Perm D 1 u = u
    simp
  map_mul' g₁ g₂ := by
    ext u
    change pr₁Perm D (g₁ * g₂) u = pr₁Perm D g₁ (pr₁Perm D g₂ u)
    simp

/-- Canonical tree-automorphism projection
`pr₂ : BMWGroup D →* (freeCayleyTree B ≃g freeCayleyTree B)`. -/
def pr₂ (D : BMWSquareComplex A B) : BMWGroup D →* (freeCayleyTree B ≃g freeCayleyTree B) :=
  (pr₁ D.symm).comp (symmEquiv D).toMonoidHom

@[simp] lemma pr₁_inl (u₀ u : FreeGroup A) : pr₁ D (inl D u₀) u = u₀ * u :=
  pr₁Perm_inl u₀ u

@[simp] lemma pr₁_inr_one (v₀ : FreeGroup B) : pr₁ D (inr D v₀) 1 = 1 := by
  change (D.embedB v₀ (1, 1)).1 = 1
  rw [D.embedB_apply_one_left]

@[simp] lemma pr₂_inr (v₀ v : FreeGroup B) : pr₂ D (inr D v₀) v = v₀ * v := by
  change pr₁ D.symm (symmEquiv D (inr D v₀)) v = v₀ * v
  rw [symmEquiv_inr, pr₁_inl]

@[simp] lemma pr₂_inl_one (u₀ : FreeGroup A) : pr₂ D (inl D u₀) 1 = 1 := by
  change pr₁ D.symm (symmEquiv D (inl D u₀)) 1 = 1
  rw [symmEquiv_inl, pr₁_inr_one]

lemma pr₁_mul (g₁ g₂ : BMWGroup D) (u : FreeGroup A) :
    pr₁ D (g₁ * g₂) u = pr₁ D g₁ (pr₁ D g₂ u) := by
  rw [map_mul]
  rfl

lemma pr₁_inv (g : BMWGroup D) (u : FreeGroup A) :
    pr₁ D g⁻¹ u = (pr₁ D g)⁻¹ u := by
  rw [map_inv]

lemma pr₂_mul (g₁ g₂ : BMWGroup D) (v : FreeGroup B) :
    pr₂ D (g₁ * g₂) v = pr₂ D g₁ (pr₂ D g₂ v) := by
  rw [map_mul]
  rfl

lemma pr₂_inv (g : BMWGroup D) (v : FreeGroup B) :
    pr₂ D g⁻¹ v = (pr₂ D g)⁻¹ v := by
  rw [map_inv]

/-- `BMWGroup D` acts transitively on `FreeGroup A × FreeGroup B` via `(pr₁, pr₂)`. -/
lemma prod_action_transitive (u : FreeGroup A) (v : FreeGroup B) :
    ∃ g : BMWGroup D, pr₁ D g 1 = u ∧ pr₂ D g 1 = v := by
  let v₀ : FreeGroup B := (pr₂ D (inl D u))⁻¹ v
  refine ⟨inl D u * inr D v₀, ?_, ?_⟩
  · simp
  · rw [pr₂_mul, pr₂_inr, mul_one]
    exact (pr₂ D (inl D u)).apply_symm_apply v

/-- `BMWGroup D` acts freely on `FreeGroup A × FreeGroup B` via `(pr₁, pr₂)`. -/
lemma eq_one_of_pr₁_pr₂_fix {g : BMWGroup D} {u : FreeGroup A} {v : FreeGroup B}
    (h1 : pr₁ D g u = u) (h2 : pr₂ D g v = v) : g = 1 := by
  obtain ⟨k, hk1, hk2⟩ := prod_action_transitive (D := D) u v
  let g' : BMWGroup D := k⁻¹ * g * k
  have hg'1 : pr₁ D g' 1 = 1 := by
    simp only [g', pr₁_mul, pr₁_inv, hk1, h1]
    rw [← hk1]
    exact (pr₁ D k).symm_apply_apply 1
  have hg'2 : pr₂ D g' 1 = 1 := by
    simp only [g', pr₂_mul, pr₂_inv, hk2, h2]
    rw [← hk2]
    exact (pr₂ D k).symm_apply_apply 1
  have hu : (g'.1 (1, 1)).1 = 1 := hg'1
  have hg'eq : g' = inr D (g'.1 (1, 1)).2 := by
    have := eq_inl_mul_inr g'
    rw [hu, map_one, one_mul] at this
    exact this
  have hv : (g'.1 (1, 1)).2 = 1 := by
    rw [hg'eq, pr₂_inr, mul_one] at hg'2
    exact hg'2
  have hg'_one : g' = 1 := by rw [hg'eq, hv, map_one]
  have hkg : k⁻¹ * g = k⁻¹ := by
    have hmul : k⁻¹ * g * k = k⁻¹ * k := hg'_one.trans (inv_mul_cancel k).symm
    exact mul_right_cancel hmul
  exact mul_left_cancel (hkg.trans (mul_one k⁻¹).symm)

lemma pr₁_preserves_parity_diff (g : BMWGroup D) (u : FreeGroup A) :
    freeGroupParity A (pr₁ D g u) * (freeGroupParity A u)⁻¹ = freeGroupParity A (pr₁ D g 1) := by
  have hB : ∀ (b : B × Bool) (u : FreeGroup A),
      freeGroupParity A (D.actB b u) = freeGroupParity A u := by
    intro b u
    induction u using FreeGroup.induction_on generalizing b with
    | one => simp
    | of a =>
      change freeGroupParity A (D.actB b (signedGen (a, true))) =
        freeGroupParity A (signedGen (a, true))
      rw [D.actB_signedGen, freeGroupParity_signedGen, freeGroupParity_signedGen]
    | inv_of a _ =>
      have hinv : (FreeGroup.of a)⁻¹ = signedGen (a, false) := rfl
      rw [hinv, D.actB_signedGen, freeGroupParity_signedGen, freeGroupParity_signedGen]
    | mul u₁ u₂ ih₁ ih₂ =>
      rw [D.actB_mul, map_mul, map_mul, ih₁, ih₂]
  have hB_all : ∀ (v : FreeGroup B) (u : FreeGroup A),
      freeGroupParity A (pr₁ D (inr D v) u) = freeGroupParity A u := by
    intro v
    induction v using FreeGroup.induction_on with
    | one => intro u; simp
    | of b =>
      intro u
      change freeGroupParity A (pr₁Perm D (inr D (signedGen (b, true))) u) = _
      rw [pr₁Perm_inr_signedGen]
      exact hB (b, true) u
    | inv_of b _ =>
      intro u
      change freeGroupParity A (pr₁Perm D (inr D (signedGen (b, false))) u) = _
      rw [pr₁Perm_inr_signedGen]
      exact hB (b, false) u
    | mul v₁ v₂ ih₁ ih₂ =>
      intro u
      rw [map_mul, pr₁_mul]
      exact (ih₁ _).trans (ih₂ u)
  rw [eq_inl_mul_inr g, pr₁_mul, pr₁_mul, pr₁_inl, pr₁_inl, pr₁_inr_one, mul_one,
    map_mul, hB_all, mul_inv_cancel_right]

/-- Parity homomorphism `BMWGroup D →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`
recording whether `pr₁ g` and `pr₂ g` preserve vertex parity on `T_A` and `T_B`. -/
def parityHom (D : BMWSquareComplex A B) :
    BMWGroup D →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun g := (freeGroupParity A (pr₁ D g 1), freeGroupParity B (pr₂ D g 1))
  map_one' := by simp
  map_mul' g₁ g₂ := by
    refine Prod.ext ?_ ?_
    · rw [pr₁_mul]
      exact eq_mul_of_mul_inv_eq (pr₁_preserves_parity_diff g₁ (pr₁ D g₂ 1))
    · rw [pr₂_mul]
      have h := pr₁_preserves_parity_diff (D := D.symm) (symmEquiv D g₁) (pr₂ D g₂ 1)
      exact eq_mul_of_mul_inv_eq h

/-- The finite-index (index `≤ 4`) parity-preserving subgroup `evenSubgroup D ≤ BMWGroup D`,
acting freely, cocompactly, and without edge inversions on `T_A × T_B`. -/
def evenSubgroup (D : BMWSquareComplex A B) : Subgroup (BMWGroup D) :=
  (parityHom D).ker

instance evenSubgroup_finiteIndex (D : BMWSquareComplex A B) : (evenSubgroup D).FiniteIndex :=
  Subgroup.finiteIndex_ker (parityHom D)

lemma evenSubgroup_preserves_parity₁ {g : BMWGroup D} (hg : g ∈ evenSubgroup D)
    (u : FreeGroup A) :
    freeGroupParity A (pr₁ D g u) = freeGroupParity A u := by
  have h1 : freeGroupParity A (pr₁ D g 1) = 1 := (Prod.ext_iff.mp hg).1
  have h2 := pr₁_preserves_parity_diff g u
  rw [h1] at h2
  exact eq_of_mul_inv_eq_one h2

lemma evenSubgroup_preserves_parity₂ {g : BMWGroup D} (hg : g ∈ evenSubgroup D)
    (v : FreeGroup B) :
    freeGroupParity B (pr₂ D g v) = freeGroupParity B v := by
  have h1 : freeGroupParity B (pr₂ D g 1) = 1 := (Prod.ext_iff.mp hg).2
  have h2 : freeGroupParity B (pr₂ D g v) * (freeGroupParity B v)⁻¹ =
      freeGroupParity B (pr₂ D g 1) :=
    pr₁_preserves_parity_diff (D := D.symm) (symmEquiv D g) v
  rw [h1] at h2
  exact eq_of_mul_inv_eq_one h2

lemma pr₂_symmEquiv_one (g : BMWGroup D) :
    pr₂ D.symm (symmEquiv D g) 1 = pr₁ D g 1 := by
  rw [eq_inl_mul_inr g, map_mul, symmEquiv_inl, symmEquiv_inr, pr₂_mul, pr₂_inl_one,
    pr₂_inr, pr₁_mul, pr₁_inr_one, pr₁_inl]

lemma symmEquiv_mem_evenSubgroup {g : BMWGroup D} (hg : g ∈ evenSubgroup D) :
    symmEquiv D g ∈ evenSubgroup D.symm := by
  change (freeGroupParity B (pr₁ D.symm (symmEquiv D g) 1),
    freeGroupParity A (pr₂ D.symm (symmEquiv D g) 1)) = (1, 1)
  rw [pr₂_symmEquiv_one]
  exact Prod.ext (Prod.ext_iff.mp hg).2 (Prod.ext_iff.mp hg).1

/-- Any parity-preserving action on `freeCayleyTree` is inversion-free. -/
lemma isInversionFreeAction_evenSubgroup_left (D : BMWSquareComplex A B) :
    (freeCayleyTree A).IsInversionFreeAction ((pr₁ D).comp (evenSubgroup D).subtype) := by
  intro g u v huv ⟨h1, _⟩
  change pr₁ D g.1 u = v at h1
  have hp := evenSubgroup_preserves_parity₁ g.2 u
  rw [h1] at hp
  rcases (freeCayleyTree_adj_iff u v).mp huv with ⟨l, rfl⟩
  rw [map_mul, freeGroupParity_signedGen] at hp
  simp at hp

lemma isInversionFreeAction_evenSubgroup_right (D : BMWSquareComplex A B) :
    (freeCayleyTree B).IsInversionFreeAction ((pr₂ D).comp (evenSubgroup D).subtype) := by
  intro g u v huv ⟨h1, _⟩
  change pr₂ D g.1 u = v at h1
  have hp := evenSubgroup_preserves_parity₂ g.2 u
  rw [h1] at hp
  rcases (freeCayleyTree_adj_iff u v).mp huv with ⟨l, rfl⟩
  rw [map_mul, freeGroupParity_signedGen] at hp
  simp at hp

/-- `evenSubgroup D` gives a free cocompact `(2|A|, 2|B|)`-regular tree-product lattice action
whenever `2 ≤ |A|` and `2 ≤ |B|`. -/
theorem isFreeCocompactTreeProductAction_evenSubgroup [Fintype A] [Fintype B]
    (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) :
    IsFreeCocompactTreeProductAction (freeCayleyTree A) (freeCayleyTree B)
      (2 * Fintype.card A) (2 * Fintype.card B)
      ((pr₁ D).comp (evenSubgroup D).subtype)
      ((pr₂ D).comp (evenSubgroup D).subtype) := by
  refine ⟨isTree_mulCayley_freeGroup A, isTree_mulCayley_freeGroup B, by omega, by omega,
    fun v ↦ ?_, fun v ↦ ?_,
    isInversionFreeAction_evenSubgroup_left D, isInversionFreeAction_evenSubgroup_right D,
    fun g v₁ v₂ h1 h2 ↦ Subtype.ext (eq_one_of_pr₁_pr₂_fix h1 h2), ?_⟩
  · simpa [freeCayleyTree, Nat.card_eq_fintype_card] using
      finite_and_ncard_neighborSet_mulCayley_freeGroup (α := A) v
  · simpa [freeCayleyTree, Nat.card_eq_fintype_card] using
      finite_and_ncard_neighborSet_mulCayley_freeGroup (α := B) v
  · let S : Set (FreeGroup A × FreeGroup B) :=
      Set.range fun q : BMWGroup D ⧸ evenSubgroup D ↦
        (pr₁ D (Quotient.out q) 1, pr₂ D (Quotient.out q) 1)
    refine ⟨S, Set.finite_range _, fun ⟨u, v⟩ ↦ ?_⟩
    obtain ⟨g, hg1, hg2⟩ := prod_action_transitive (D := D) u v
    let q : BMWGroup D ⧸ evenSubgroup D := QuotientGroup.mk g
    let r : BMWGroup D := Quotient.out q
    have hmem : g * r⁻¹ ∈ evenSubgroup D := by
      have hq : QuotientGroup.mk r = (QuotientGroup.mk g : BMWGroup D ⧸ evenSubgroup D) :=
        Quotient.out_eq q
      have hrel : r⁻¹ * g ∈ evenSubgroup D := QuotientGroup.eq.mp hq
      have hnorm : (evenSubgroup D).Normal := (parityHom D).normal_ker
      simpa [mul_assoc] using hnorm.conj_mem (r⁻¹ * g) hrel r
    refine ⟨(pr₁ D r 1, pr₂ D r 1), ⟨q, rfl⟩, ⟨g * r⁻¹, hmem⟩, ?_⟩
    exact Prod.ext
      (by
        change pr₁ D (g * r⁻¹) (pr₁ D r 1) = u
        rw [← pr₁_mul, inv_mul_cancel_right, hg1])
      (by
        change pr₂ D (g * r⁻¹) (pr₂ D r 1) = v
        rw [← pr₂_mul, inv_mul_cancel_right, hg2])

end BMWGroup

/-! ### 3. Legal Edge-Coloring, Local Permutations, and Finite Generation -/

section LegalColoring

/-- Two signed generators are equal iff their `(letter, sign)` pairs are equal. -/
lemma signedGen_injective {α : Type*} : Function.Injective (signedGen (α := α)) := by
  intro ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h
  let φ : FreeGroup α →* Multiplicative ℤ :=
    FreeGroup.lift fun x ↦ @ite _ (x = a₁) (Classical.propDecidable _) (Multiplicative.ofAdd 1) 1
  have hφ := congrArg (fun u ↦ Multiplicative.toAdd (φ u)) h
  have h1 : Multiplicative.toAdd (φ (signedGen (a₁, s₁))) = if s₁ then 1 else -1 := by
    cases s₁ <;> simp [φ, signedGen]
  have h2 : Multiplicative.toAdd (φ (signedGen (a₂, s₂))) =
      @ite _ (a₂ = a₁) (Classical.propDecidable _) (if s₂ then 1 else -1) 0 := by
    by_cases ha : a₂ = a₁ <;> cases s₂ <;> simp [φ, signedGen, ha]
  rw [h1, h2] at hφ
  by_cases ha : a₂ = a₁
  · subst ha
    simp only [↓reduceIte] at hφ
    cases s₁ <;> cases s₂ <;> simp_all
  · simp only [ha, ↓reduceIte] at hφ
    cases s₁ <;> simp at hφ

/-- Equivalence between neighbors of `u` in `freeCayleyTree α` and signed letters `α × Bool`,
sending `u * signedGen l ↦ l`. -/
noncomputable def freeCayleyNeighborEquiv (α : Type*) (u : FreeGroup α) :
    (freeCayleyTree α).neighborSet u ≃ α × Bool :=
  (Equiv.ofBijective
    (fun l : α × Bool ↦
      (⟨u * signedGen l, (freeCayleyTree_adj_iff u _).mpr ⟨l, rfl⟩⟩ :
        (freeCayleyTree α).neighborSet u))
    ⟨fun l₁ l₂ h ↦ signedGen_injective (mul_left_cancel (congrArg Subtype.val h)),
     fun ⟨v, hv⟩ ↦ by
       rcases (freeCayleyTree_adj_iff u v).mp hv with ⟨l, rfl⟩
       exact ⟨l, rfl⟩⟩).symm

@[simp] lemma freeCayleyNeighborEquiv_symm_apply {α : Type*} (u : FreeGroup α) (l : α × Bool) :
    ((freeCayleyNeighborEquiv α u).symm l : FreeGroup α) = u * signedGen l := rfl

lemma freeCayleyNeighborEquiv_apply {α : Type*} (u : FreeGroup α) (l : α × Bool)
    (h : (freeCayleyTree α).Adj u (u * signedGen l)) :
    freeCayleyNeighborEquiv α u ⟨u * signedGen l, h⟩ = l :=
  (freeCayleyNeighborEquiv α u).apply_symm_apply l

/-- Involution on signed letters `α × Bool` flipping the orientation bit. -/
def invLetterPerm (α : Type*) : Equiv.Perm (α × Bool) where
  toFun := invLetter
  invFun := invLetter
  left_inv := invLetter_invLetter
  right_inv := invLetter_invLetter

/-- Legal edge-coloring of `freeCayleyTree α` by `α × Bool`: at even-parity vertices `u`,
`u * signedGen l` gets color `l`; at odd-parity vertices `u`, it gets color `invLetter l`. -/
noncomputable def freeCayleyColor (α : Type*) (u : FreeGroup α) :
    (freeCayleyTree α).neighborSet u ≃ α × Bool :=
  @ite _ (freeGroupParity α u = 1) (Classical.propDecidable _)
    (freeCayleyNeighborEquiv α u)
    ((freeCayleyNeighborEquiv α u).trans (invLetterPerm α))

lemma freeCayleyColor_eq_even {α : Type*} {u : FreeGroup α} (hu : freeGroupParity α u = 1) :
    freeCayleyColor α u = freeCayleyNeighborEquiv α u := by
  rw [freeCayleyColor]; simp only [hu, ↓reduceIte]

lemma freeCayleyColor_eq_odd {α : Type*} {u : FreeGroup α} (hu : freeGroupParity α u ≠ 1) :
    freeCayleyColor α u = (freeCayleyNeighborEquiv α u).trans (invLetterPerm α) := by
  rw [freeCayleyColor]; simp only [hu, ↓reduceIte]

lemma freeCayleyColor_symm_edge {α : Type*} {u v : FreeGroup α}
    (h : (freeCayleyTree α).Adj u v) :
    freeCayleyColor α u ⟨v, h⟩ = freeCayleyColor α v ⟨u, h.symm⟩ := by
  rcases (freeCayleyTree_adj_iff u v).mp h with ⟨l, rfl⟩
  have h1 : freeCayleyNeighborEquiv α u ⟨u * signedGen l, h⟩ = l :=
    freeCayleyNeighborEquiv_apply u l h
  have hu : u = (u * signedGen l) * signedGen (invLetter l) := by
    simp [mul_assoc]
  have h2 : freeCayleyNeighborEquiv α (u * signedGen l) ⟨u, h.symm⟩ = invLetter l := by
    have h' : (freeCayleyNeighborEquiv α (u * signedGen l)).symm (invLetter l) = ⟨u, h.symm⟩ :=
      Subtype.ext hu.symm
    rw [← h']
    exact (freeCayleyNeighborEquiv α (u * signedGen l)).apply_symm_apply (invLetter l)
  have hpar : freeGroupParity α (u * signedGen l) =
      freeGroupParity α u * Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [map_mul, freeGroupParity_signedGen]
  by_cases hp : freeGroupParity α u = 1
  · have hp' : freeGroupParity α (u * signedGen l) ≠ 1 := by
      rw [hpar, hp, one_mul]
      intro hc
      exact absurd (congrArg Multiplicative.toAdd hc) (by decide)
    simp only [freeCayleyColor, hp, hp', ↓reduceIte, Equiv.trans_apply, h1, h2]
    exact (invLetter_invLetter l).symm
  · have hz : Multiplicative.toAdd (freeGroupParity α u) = (1 : ZMod 2) := by
      have h0 : Multiplicative.toAdd (freeGroupParity α u) ≠ 0 := fun h0 ↦ hp (by
        change Multiplicative.ofAdd (Multiplicative.toAdd (freeGroupParity α u)) =
          Multiplicative.ofAdd 0
        rw [h0])
      have hcases : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact hcases _ h0
    have hp' : freeGroupParity α (u * signedGen l) = 1 := by
      rw [hpar]
      change Multiplicative.ofAdd (Multiplicative.toAdd (freeGroupParity α u) + 1) =
        Multiplicative.ofAdd 0
      rw [hz]
      rfl
    simp only [freeCayleyColor, hp, hp', ↓reduceIte, Equiv.trans_apply, h1, h2]
    rfl

/-- Local permutation of a graph automorphism `g : T ≃g T` at vertex `u` with respect to
a family of neighbor labelings `c : ∀ x, T.neighborSet x ≃ ι`. -/
def localPerm {V ι : Type*} {T : SimpleGraph V}
    (c : ∀ x : V, T.neighborSet x ≃ ι) (g : T ≃g T) (u : V) : Equiv.Perm ι :=
  ((c u).symm.trans
    { toFun := fun w : T.neighborSet u ↦
        (⟨g w.1, g.map_rel_iff.mpr w.2⟩ : T.neighborSet (g u))
      invFun := fun w : T.neighborSet (g u) ↦
        (⟨g.symm w.1, by
          have := g.symm.map_rel_iff.mpr w.2
          simpa using this⟩ : T.neighborSet u)
      left_inv := fun w ↦ Subtype.ext (g.symm_apply_apply w.1)
      right_inv := fun w ↦ Subtype.ext (g.apply_symm_apply w.1) }).trans (c (g u))

lemma localPerm_apply {V ι : Type*} {T : SimpleGraph V}
    (c : ∀ x : V, T.neighborSet x ≃ ι) (g : T ≃g T) (u : V) (i : ι) :
    localPerm c g u i = c (g u) ⟨g ((c u).symm i).1, g.map_rel_iff.mpr ((c u).symm i).2⟩ := rfl

lemma localPerm_mul {V ι : Type*} {T : SimpleGraph V}
    (c : ∀ x : V, T.neighborSet x ≃ ι) (g₁ g₂ : T ≃g T) (u : V) :
    localPerm c (g₁ * g₂) u = localPerm c g₁ (g₂ u) * localPerm c g₂ u := by
  apply Equiv.ext
  intro i
  simp only [localPerm_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  rfl

lemma localPerm_one {V ι : Type*} {T : SimpleGraph V}
    (c : ∀ x : V, T.neighborSet x ≃ ι) (u : V) :
    localPerm c 1 u = 1 := by
  apply Equiv.ext
  intro i
  rw [localPerm_apply, Equiv.Perm.one_apply]
  exact (c u).eq_symm_apply.mp (Subtype.ext rfl)

/-- The horizontal local permutation induced by a signed vertical letter `b` in `D`. -/
def BMWSquareComplex.stepPermA {A B : Type*} (D : BMWSquareComplex A B) (b : B × Bool) :
    Equiv.Perm (A × Bool) where
  toFun a := (D.step b a).1
  invFun a := (D.step (invLetter b) a).1
  left_inv a := by
    have h := D.step_inv_b b a
    exact congrArg Prod.fst h
  right_inv a := by
    have h := D.step_inv_b (invLetter b) a
    simpa using congrArg Prod.fst h

lemma BMWSquareComplex.stepPermA_invLetter {A B : Type*} (D : BMWSquareComplex A B)
    (b : B × Bool) : D.stepPermA (invLetter b) = (D.stepPermA b)⁻¹ :=
  Equiv.ext fun _ ↦ rfl

lemma localPerm_freeCayleyNeighbor_pr₁_inl {A B : Type*} (D : BMWSquareComplex A B)
    (u₀ u : FreeGroup A) :
    localPerm (freeCayleyNeighborEquiv A) (BMWGroup.pr₁ D (BMWGroup.inl D u₀)) u = 1 := by
  apply Equiv.ext
  intro l
  rw [localPerm_apply, Equiv.Perm.one_apply]
  refine (freeCayleyNeighborEquiv A _).eq_symm_apply.mp (Subtype.ext ?_)
  simp [mul_assoc]

lemma localPerm_freeCayleyNeighbor_pr₁_inr_signedGen {A B : Type*} (D : BMWSquareComplex A B)
    (b : B × Bool) (u : FreeGroup A) :
    localPerm (freeCayleyNeighborEquiv A) (BMWGroup.pr₁ D (BMWGroup.inr D (signedGen b))) u =
      D.stepPermA (D.cocB b u) := by
  apply Equiv.ext
  intro l
  rw [localPerm_apply]
  refine (freeCayleyNeighborEquiv A _).eq_symm_apply.mp (Subtype.ext ?_)
  have h1 : BMWGroup.pr₁ D (BMWGroup.inr D (signedGen b)) u = D.actB b u :=
    BMWGroup.pr₁Perm_inr_signedGen b u
  have h2 : BMWGroup.pr₁ D (BMWGroup.inr D (signedGen b)) (u * signedGen l) =
      D.actB b (u * signedGen l) :=
    BMWGroup.pr₁Perm_inr_signedGen b (u * signedGen l)
  change BMWGroup.pr₁ D (BMWGroup.inr D (signedGen b)) (u * signedGen l) =
    BMWGroup.pr₁ D (BMWGroup.inr D (signedGen b)) u * signedGen (D.step (D.cocB b u) l).1
  rw [h1, h2, D.actB_mul, D.actB_signedGen]

lemma localPerm_freeCayleyColor_eq_of_parity {A : Type*}
    (g : freeCayleyTree A ≃g freeCayleyTree A) (u : FreeGroup A)
    (hp : freeGroupParity A (g u) = freeGroupParity A u) :
    localPerm (freeCayleyColor A) g u =
      @ite _ (freeGroupParity A u = 1) (Classical.propDecidable _)
        (localPerm (freeCayleyNeighborEquiv A) g u)
        (invLetterPerm A * localPerm (freeCayleyNeighborEquiv A) g u * invLetterPerm A) := by
  apply Equiv.ext
  intro l
  by_cases h : freeGroupParity A u = 1
  · have hg : freeGroupParity A (g u) = 1 := hp.trans h
    simp only [localPerm, freeCayleyColor, h, hg, ↓reduceIte]
  · have hg : freeGroupParity A (g u) ≠ 1 := fun hc ↦ h (hp.symm.trans hc)
    simp only [localPerm, freeCayleyColor, h, hg, ↓reduceIte, Equiv.Perm.mul_apply]
    rfl

/-- If every vertical generator `b` induces an even horizontal permutation `D.stepPermA b`,
then every element of `evenSubgroup D` has alternating local permutation at every vertex of
`freeCayleyTree A` with respect to the legal coloring `freeCayleyColor A`. -/
theorem localPerm_mem_alternatingGroup_of_even_stepPermA {A B : Type*}
    [Fintype A] [DecidableEq A] (D : BMWSquareComplex A B)
    (heven : ∀ b : B × Bool, D.stepPermA b ∈ alternatingGroup (A × Bool))
    {g : BMWGroup D} (hg : g ∈ BMWGroup.evenSubgroup D) (u : FreeGroup A) :
    localPerm (freeCayleyColor A) (BMWGroup.pr₁ D g) u ∈ alternatingGroup (A × Bool) := by
  have hnbr : ∀ (g₀ : BMWGroup D) (u : FreeGroup A),
      localPerm (freeCayleyNeighborEquiv A) (BMWGroup.pr₁ D g₀) u ∈
        alternatingGroup (A × Bool) := by
    have hB : ∀ (v : FreeGroup B) (u : FreeGroup A),
        localPerm (freeCayleyNeighborEquiv A) (BMWGroup.pr₁ D (BMWGroup.inr D v)) u ∈
          alternatingGroup (A × Bool) := by
      intro v
      induction v using FreeGroup.induction_on with
      | one =>
        intro u
        rw [map_one, map_one, localPerm_one]
        exact one_mem _
      | of b =>
        intro u
        change localPerm (freeCayleyNeighborEquiv A)
          (BMWGroup.pr₁ D (BMWGroup.inr D (signedGen (b, true)))) u ∈ _
        rw [localPerm_freeCayleyNeighbor_pr₁_inr_signedGen]
        exact heven _
      | inv_of b _ =>
        intro u
        have hinv : (FreeGroup.of b)⁻¹ = signedGen (b, false) := rfl
        rw [hinv, localPerm_freeCayleyNeighbor_pr₁_inr_signedGen]
        exact heven _
      | mul v₁ v₂ ih₁ ih₂ =>
        intro u
        rw [map_mul, map_mul, localPerm_mul]
        exact mul_mem (ih₁ _) (ih₂ u)
    intro g₀ u
    rw [BMWGroup.eq_inl_mul_inr g₀, map_mul, localPerm_mul, localPerm_freeCayleyNeighbor_pr₁_inl,
      one_mul]
    exact hB _ u
  rw [localPerm_freeCayleyColor_eq_of_parity _ u (BMWGroup.evenSubgroup_preserves_parity₁ hg u)]
  split_ifs
  · exact hnbr g u
  · rw [Equiv.Perm.mem_alternatingGroup]
    have hs : Equiv.Perm.sign (localPerm (freeCayleyNeighborEquiv A) (BMWGroup.pr₁ D g) u) = 1 :=
      (Equiv.Perm.mem_alternatingGroup).mp (hnbr g u)
    simp [map_mul, hs]

/-- At the base vertex `1`, `inr D v` induces the homomorphism `FreeGroup.lift (stepPermA · true)`
under the legal coloring `freeCayleyColor A`. -/
lemma localPerm_freeCayleyColor_pr₁_inr_one {A B : Type*}
    (D : BMWSquareComplex A B) (v : FreeGroup B) :
    localPerm (freeCayleyColor A) (BMWGroup.pr₁ D (BMWGroup.inr D v)) 1 =
      FreeGroup.lift (fun b ↦ D.stepPermA (b, true)) v := by
  have hp : freeGroupParity A (BMWGroup.pr₁ D (BMWGroup.inr D v) 1) = freeGroupParity A 1 := by
    rw [BMWGroup.pr₁_inr_one]
  rw [localPerm_freeCayleyColor_eq_of_parity _ 1 hp]
  clear hp
  simp only [map_one, ↓reduceIte]
  induction v using FreeGroup.induction_on with
  | one => rw [map_one, map_one, map_one, localPerm_one]
  | of b =>
    change localPerm (freeCayleyNeighborEquiv A)
      (BMWGroup.pr₁ D (BMWGroup.inr D (signedGen (b, true)))) 1 = D.stepPermA (b, true)
    rw [localPerm_freeCayleyNeighbor_pr₁_inr_signedGen, D.cocB_one]
  | inv_of b _ =>
    have hinv : (FreeGroup.of b)⁻¹ = signedGen (b, false) := rfl
    have hrhs : FreeGroup.lift (fun b ↦ D.stepPermA (b, true)) (FreeGroup.of b)⁻¹ =
        (D.stepPermA (b, true))⁻¹ := by simp
    rw [hrhs, hinv, localPerm_freeCayleyNeighbor_pr₁_inr_signedGen, D.cocB_one]
    exact D.stepPermA_invLetter (b, true)
  | mul v₁ v₂ ih₁ ih₂ =>
    rw [map_mul, map_mul, map_mul, localPerm_mul, BMWGroup.pr₁_inr_one, ih₁, ih₂]

/-- When `A` and `B` are finite, `BMWGroup D` is finitely generated. -/
instance BMWGroup.instFG {A B : Type*} [Finite A] [Finite B] (D : BMWSquareComplex A B) :
    Group.FG (BMWGroup D) := by
  rw [Group.fg_iff]
  let S : Set (BMWGroup D) :=
    Set.range (fun a : A ↦ BMWGroup.inl D (FreeGroup.of a)) ∪
      Set.range (fun b : B ↦ BMWGroup.inr D (FreeGroup.of b))
  refine ⟨S, eq_top_iff.mpr fun g _ ↦ ?_, (Set.finite_range _).union (Set.finite_range _)⟩
  rw [BMWGroup.eq_inl_mul_inr g]
  have hA : ∀ u : FreeGroup A, BMWGroup.inl D u ∈ Subgroup.closure S := by
    intro u
    induction u using FreeGroup.induction_on with
    | one => rw [map_one]; exact one_mem _
    | of a => exact Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)
    | inv_of a ha => rw [map_inv]; exact inv_mem ha
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  have hB : ∀ v : FreeGroup B, BMWGroup.inr D v ∈ Subgroup.closure S := by
    intro v
    induction v using FreeGroup.induction_on with
    | one => rw [map_one]; exact one_mem _
    | of b => exact Subgroup.subset_closure (Or.inr ⟨b, rfl⟩)
    | inv_of b hb => rw [map_inv]; exact inv_mem hb
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  exact mul_mem (hA _) (hB _)

end LegalColoring

end BMWCore

end Group.BurgerMozes


