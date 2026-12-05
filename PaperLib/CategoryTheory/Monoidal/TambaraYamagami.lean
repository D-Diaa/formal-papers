module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tambara–Yamagami Fusion Rings, Bicharacters, and Pentagon Coherence

Given an additive commutative group `A`, Tambara and Yamagami (1998) classified all semisimple
tensor categories whose simple objects consist of invertible group-graded objects indexed by `A`
together with a single non-invertible self-dual object `duality` satisfying the fusion law
`duality * duality = ∑ a : A, grp a`. Up to equivalence, coherent associators (`F`-symbols) for
this fusion ring are parameterized by pairs `(χ, τ)` consisting of a symmetric non-degenerate
bicharacter `χ : A → A → kˣ` and a scalar `τ : k` satisfying `|A| * τ ^ 2 = 1`.

This module develops the domain-agnostic algebraic and combinatorial core of Tambara–Yamagami
fusion theory over finite additive commutative groups `A` and commutative rings/fields `k`:

1. **Simple-object index type and fusion multiplicities**: `TambaraYamagamiObj A`, its equivalence
   with `Option A`, cardinality `|A| + 1`, and `tambaraYamagamiFusion` with commutativity, unit
   laws, and associativity.
2. **Grothendieck fusion ring and quantum dimensions**: `TambaraYamagamiRing A` equipped with a
   `CommRing` structure matching convolution against `tambaraYamagamiFusion`, basis elements
   `ofGrp a` and `dualityElem`, and `tambaraYamagamiQDimHom : TambaraYamagamiRing A →+* ℝ` of
   global dimension `2 * |A|`.
3. **Symmetric non-degenerate bicharacters and Fourier orthogonality**: `IsSymmetricBicharacter`,
   `IsNondegenerateBicharacter`, `sum_bicharacter_eq_ite`, and `IsTambaraYamagamiPair χ τ`.
4. **Moore–Seiberg `F`-symbols, exact pentagon equivalence, and gauge invariance**:
   `tambaraYamagamiFSymbol`, `SatisfiesPentagon`, `tambaraYamagami_pentagon_iff`, and trivalent
   gauge invariance `gaugeTransformFSymbol`.
5. **Cyclic `ZMod N` specialization over `ℂ` and sharpness witnesses**:
   `zmodTambaraYamagamiBicharacter`, `zmodTambaraYamagamiTau`, positive coherence instances on
   `ZMod 2` and `ZMod 3`, and sharpness counterexamples `not_satisfiesPentagon_zmod_tau_one` and
   `not_satisfiesPentagon_zmod3_flipped_phase`.

## Main declarations

* `CategoryTheory.TambaraYamagamiObj`, `CategoryTheory.tambaraYamagamiObjEquivOption`,
  `CategoryTheory.tambaraYamagamiFusion`: simple-object index set and fusion multiplicities.
* `CategoryTheory.TambaraYamagamiRing`, `CategoryTheory.TambaraYamagamiRing.ofGrp`,
  `CategoryTheory.TambaraYamagamiRing.dualityElem`, `CategoryTheory.tambaraYamagamiQDim`,
  `CategoryTheory.tambaraYamagamiQDimHom`: Grothendieck fusion ring and quantum dimension.
* `CategoryTheory.IsSymmetricBicharacter`, `CategoryTheory.IsNondegenerateBicharacter`,
  `CategoryTheory.sum_bicharacter_eq_ite`, `CategoryTheory.IsTambaraYamagamiPair`: symmetric
  non-degenerate bicharacters, Fourier orthogonality, and Tambara–Yamagami parameter pairs.
* `CategoryTheory.tambaraYamagamiFSymbol`, `CategoryTheory.SatisfiesPentagon`,
  `CategoryTheory.tambaraYamagami_pentagon_iff`, `CategoryTheory.gaugeTransformFSymbol`:
  normalized `F`-matrix, Moore–Seiberg pentagon coherence equivalence, and gauge invariance.
* `CategoryTheory.zmodTambaraYamagamiBicharacter`, `CategoryTheory.zmodTambaraYamagamiTau`,
  `CategoryTheory.tambaraYamagamiFlippedFSymbol`,
  `CategoryTheory.not_satisfiesPentagon_zmod_tau_one`,
  `CategoryTheory.not_satisfiesPentagon_zmod3_flipped_phase`: cyclic `ZMod N` models over `ℂ` and
  sharpness witnesses.
-/

@[expose] public section

namespace CategoryTheory

/-! ### 1. Simple-object index type and fusion multiplicities -/

/-- Index type for the simple objects of a Tambara–Yamagami fusion category attached to `A`:
an invertible object `grp a` for each `a : A` together with a non-invertible self-dual object
`duality`. -/
inductive TambaraYamagamiObj (A : Type*)
  /-- Invertible simple object graded by `a : A`. -/
  | grp (a : A)
  /-- Non-invertible self-dual simple object. -/
  | duality
  deriving DecidableEq

section ObjInstances

variable {A : Type*}

/-- Pointed `Inhabited` instance on `TambaraYamagamiObj A` selecting the unit grade `grp 0`. -/
instance instInhabitedTambaraYamagamiObj [Zero A] : Inhabited (TambaraYamagamiObj A) := ⟨.grp 0⟩

/-- `TambaraYamagamiObj A` has at least two distinct elements whenever `A` is nonempty. -/
instance instNontrivialTambaraYamagamiObj [Nonempty A] : Nontrivial (TambaraYamagamiObj A) :=
  let ⟨a⟩ := ‹Nonempty A›
  ⟨⟨.grp a, .duality, by simp⟩⟩

/-- Canonical equivalence identifying `TambaraYamagamiObj A` with `Option A`. -/
def tambaraYamagamiObjEquivOption (A : Type*) : TambaraYamagamiObj A ≃ Option A where
  toFun | .grp a => some a | .duality => none
  invFun | some a => .grp a | none => .duality
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

theorem tambaraYamagamiObjEquivOption_def (x : TambaraYamagamiObj A) :
    tambaraYamagamiObjEquivOption A x = match x with | .grp a => some a | .duality => none := rfl

@[simp, grind =] theorem tambaraYamagamiObjEquivOption_grp (a : A) :
    tambaraYamagamiObjEquivOption A (.grp a) = some a := rfl

@[simp, grind =] theorem tambaraYamagamiObjEquivOption_duality :
    tambaraYamagamiObjEquivOption A .duality = none := rfl

@[simp, grind =] theorem tambaraYamagamiObjEquivOption_symm_some (a : A) :
    (tambaraYamagamiObjEquivOption A).symm (some a) = .grp a := rfl

@[simp, grind =] theorem tambaraYamagamiObjEquivOption_symm_none :
    (tambaraYamagamiObjEquivOption A).symm none = .duality := rfl

/-- Finite-type instance on `TambaraYamagamiObj A` transported from `Option A`. -/
instance instFintypeTambaraYamagamiObj [Fintype A] : Fintype (TambaraYamagamiObj A) :=
  Fintype.ofEquiv (Option A) (tambaraYamagamiObjEquivOption A).symm

/-- A Tambara–Yamagami category over `A` has `|A| + 1` simple objects. -/
@[simp] theorem card_tambaraYamagamiObj [Fintype A] :
    Fintype.card (TambaraYamagamiObj A) = Fintype.card A + 1 := by
  rw [Fintype.card_congr (tambaraYamagamiObjEquivOption A), Fintype.card_option]

/-- Decomposes a finite sum over `TambaraYamagamiObj A` into the group sector plus `duality`. -/
theorem sum_tambaraYamagamiObj {M : Type*} [Fintype A] [AddCommMonoid M]
    (f : TambaraYamagamiObj A → M) :
    ∑ x : TambaraYamagamiObj A, f x = (∑ a : A, f (.grp a)) + f .duality := by
  rw [← (tambaraYamagamiObjEquivOption A).symm.sum_comp, Fintype.sum_option, add_comm]
  rfl

end ObjInstances

section FusionMultiplicity

/-- Fusion multiplicity `N_{x, y}^z` of the Tambara–Yamagami fusion rules over `A`. -/
def tambaraYamagamiFusion {A : Type*} [AddGroup A] [DecidableEq A]
    (x y z : TambaraYamagamiObj A) : ℕ :=
  match x, y, z with
  | .grp a, .grp b, .grp c => if a + b = c then 1 else 0
  | .grp _, .duality, .duality => 1
  | .duality, .grp _, .duality => 1
  | .duality, .duality, .grp _ => 1
  | _, _, _ => 0

theorem tambaraYamagamiFusion_def {A : Type*} [AddGroup A] [DecidableEq A]
    (x y z : TambaraYamagamiObj A) :
    tambaraYamagamiFusion x y z =
      match x, y, z with
      | .grp a, .grp b, .grp c => if a + b = c then 1 else 0
      | .grp _, .duality, .duality => 1
      | .duality, .grp _, .duality => 1
      | .duality, .duality, .grp _ => 1
      | _, _, _ => 0 := rfl

section AddGroupFusion

variable {A : Type*} [AddGroup A] [DecidableEq A]

@[simp, grind =] theorem tambaraYamagamiFusion_grp_grp_grp (a b c : A) :
    tambaraYamagamiFusion (.grp a) (.grp b) (.grp c) = if a + b = c then 1 else 0 := rfl

@[simp, grind =] theorem tambaraYamagamiFusion_grp_grp_duality (a b : A) :
    tambaraYamagamiFusion (.grp a) (.grp b) .duality = 0 := rfl

@[simp, grind =] theorem tambaraYamagamiFusion_grp_duality_grp (a c : A) :
    tambaraYamagamiFusion (.grp a) .duality (.grp c) = 0 := rfl

@[simp, grind =] theorem tambaraYamagamiFusion_grp_duality_duality (a : A) :
    tambaraYamagamiFusion (.grp a) .duality .duality = 1 := rfl

@[simp, grind =] theorem tambaraYamagamiFusion_duality_grp_grp (b c : A) :
    tambaraYamagamiFusion .duality (.grp b) (.grp c) = 0 := rfl

@[simp, grind =] theorem tambaraYamagamiFusion_duality_grp_duality (b : A) :
    tambaraYamagamiFusion .duality (.grp b) .duality = 1 := rfl

@[simp, grind =] theorem tambaraYamagamiFusion_duality_duality_grp (c : A) :
    tambaraYamagamiFusion .duality .duality (.grp c) = 1 := rfl

@[simp, grind =] theorem tambaraYamagamiFusion_duality_duality_duality :
    tambaraYamagamiFusion (.duality : TambaraYamagamiObj A) .duality .duality = 0 := rfl

/-- Left unit law for `tambaraYamagamiFusion`: fusing with `grp 0` on the left is Kronecker's
delta. -/
@[simp] theorem tambaraYamagamiFusion_grp_zero_left (y z : TambaraYamagamiObj A) :
    tambaraYamagamiFusion (.grp 0) y z = if y = z then 1 else 0 := by
  cases y <;> cases z <;> simp

/-- Right unit law for `tambaraYamagamiFusion`: fusing with `grp 0` on the right is Kronecker's
delta. -/
@[simp] theorem tambaraYamagamiFusion_grp_zero_right (x z : TambaraYamagamiObj A) :
    tambaraYamagamiFusion x (.grp 0) z = if x = z then 1 else 0 := by
  cases x <;> cases z <;> simp

/-- Associativity of the Tambara–Yamagami fusion multiplicities over any finite group `A`. -/
theorem tambaraYamagamiFusion_assoc [Fintype A] (x y z w : TambaraYamagamiObj A) :
    ∑ p : TambaraYamagamiObj A, tambaraYamagamiFusion x y p * tambaraYamagamiFusion p z w =
      ∑ q : TambaraYamagamiObj A, tambaraYamagamiFusion x q w * tambaraYamagamiFusion y z q := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp only [sum_tambaraYamagamiObj,
    tambaraYamagamiFusion_grp_grp_grp, tambaraYamagamiFusion_grp_grp_duality,
    tambaraYamagamiFusion_grp_duality_grp, tambaraYamagamiFusion_grp_duality_duality,
    tambaraYamagamiFusion_duality_grp_grp, tambaraYamagamiFusion_duality_grp_duality,
    tambaraYamagamiFusion_duality_duality_grp, tambaraYamagamiFusion_duality_duality_duality,
    mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rename_i a b c d
    rw [Finset.sum_eq_single (a + b), Finset.sum_eq_single (b + c)]
    · simp [add_assoc]
    · intro q _ hq; simp [hq.symm]
    · simp
    · intro p _ hp; simp [hp.symm]
    · simp
  · rename_i a d
    rw [Finset.sum_eq_single (-a + d)]
    · simp
    · intro q _ hq
      have hne : a + q ≠ d := fun h ↦ hq (eq_neg_add_of_add_eq h)
      simp [hne]
    · simp
  · rename_i c d
    rw [Finset.sum_eq_single (d - c)]
    · simp
    · intro p _ hp
      have hne : p + c ≠ d := fun h ↦ hp (eq_sub_of_add_eq h)
      simp [hne]
    · simp

end AddGroupFusion

/-- Commutativity of `tambaraYamagamiFusion` when `A` is an additive commutative group. -/
theorem tambaraYamagamiFusion_comm {A : Type*} [AddCommGroup A] [DecidableEq A]
    (x y z : TambaraYamagamiObj A) :
    tambaraYamagamiFusion x y z = tambaraYamagamiFusion y x z := by
  cases x <;> cases y <;> cases z <;> simp [add_comm]

end FusionMultiplicity

/-! ### 2. Grothendieck fusion ring and quantum dimensions -/

/-- The Grothendieck fusion ring of a Tambara–Yamagami category over `A`, realized on formal
`ℤ`-linear combinations `TambaraYamagamiObj A → ℤ`. -/
@[ext]
structure TambaraYamagamiRing (A : Type*) where
  /-- Coefficient of each simple object in the formal `ℤ`-linear combination. -/
  coeff : TambaraYamagamiObj A → ℤ

namespace TambaraYamagamiRing

section RingStructure

variable {A : Type*}

/-- Zero element of `TambaraYamagamiRing A`. -/
instance instZero : Zero (TambaraYamagamiRing A) := ⟨⟨0⟩⟩

/-- Pointwise addition on `TambaraYamagamiRing A`. -/
instance instAdd : Add (TambaraYamagamiRing A) := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩

/-- Pointwise negation on `TambaraYamagamiRing A`. -/
instance instNeg : Neg (TambaraYamagamiRing A) := ⟨fun x ↦ ⟨-x.coeff⟩⟩

/-- Pointwise subtraction on `TambaraYamagamiRing A`. -/
instance instSub : Sub (TambaraYamagamiRing A) := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩

/-- Natural-number scalar multiplication on `TambaraYamagamiRing A`. -/
instance instSMulNat : SMul ℕ (TambaraYamagamiRing A) := ⟨fun n x ↦ ⟨n • x.coeff⟩⟩

/-- Integer scalar multiplication on `TambaraYamagamiRing A`. -/
instance instSMulInt : SMul ℤ (TambaraYamagamiRing A) := ⟨fun n x ↦ ⟨n • x.coeff⟩⟩

@[simp, grind =] theorem zero_coeff (u : TambaraYamagamiObj A) :
    (0 : TambaraYamagamiRing A).coeff u = 0 := rfl

@[simp, grind =] theorem add_coeff (x y : TambaraYamagamiRing A) (u : TambaraYamagamiObj A) :
    (x + y).coeff u = x.coeff u + y.coeff u := rfl

@[simp, grind =] theorem neg_coeff (x : TambaraYamagamiRing A) (u : TambaraYamagamiObj A) :
    (-x).coeff u = -x.coeff u := rfl

@[simp, grind =] theorem sub_coeff (x y : TambaraYamagamiRing A) (u : TambaraYamagamiObj A) :
    (x - y).coeff u = x.coeff u - y.coeff u := rfl

@[simp, grind =] theorem nsmul_coeff (n : ℕ) (x : TambaraYamagamiRing A)
    (u : TambaraYamagamiObj A) : (n • x).coeff u = n • x.coeff u := rfl

@[simp, grind =] theorem zsmul_coeff (n : ℤ) (x : TambaraYamagamiRing A)
    (u : TambaraYamagamiObj A) : (n • x).coeff u = n • x.coeff u := rfl

/-- Underlying additive commutative group structure on `TambaraYamagamiRing A`. -/
instance instAddCommGroup : AddCommGroup (TambaraYamagamiRing A) where
  add_assoc _ _ _ := TambaraYamagamiRing.ext <| funext fun _ ↦ add_assoc _ _ _
  zero_add _ := TambaraYamagamiRing.ext <| funext fun _ ↦ zero_add _
  add_zero _ := TambaraYamagamiRing.ext <| funext fun _ ↦ add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := TambaraYamagamiRing.ext <| funext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := TambaraYamagamiRing.ext <| funext fun _ ↦ succ_nsmul _ _
  neg_add_cancel _ := TambaraYamagamiRing.ext <| funext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := TambaraYamagamiRing.ext <| funext fun _ ↦ sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' _ := TambaraYamagamiRing.ext <| funext fun _ ↦ zero_zsmul _
  zsmul_succ' _ _ := TambaraYamagamiRing.ext <| funext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := TambaraYamagamiRing.ext <| funext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  add_comm _ _ := TambaraYamagamiRing.ext <| funext fun _ ↦ add_comm _ _

@[simp] theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → TambaraYamagamiRing A)
    (u : TambaraYamagamiObj A) :
    (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u :=
  map_sum (AddMonoidHom.mk' (fun x : TambaraYamagamiRing A ↦ x.coeff u) fun _ _ ↦ rfl) f s

/-- Basis element `[grp a]` in `TambaraYamagamiRing A`. -/
noncomputable def ofGrp (a : A) : TambaraYamagamiRing A := ⟨Finsupp.single (.grp a) 1⟩

/-- Basis element `[duality]` in `TambaraYamagamiRing A`. -/
noncomputable def dualityElem : TambaraYamagamiRing A := ⟨Finsupp.single .duality 1⟩

theorem ofGrp_def (a : A) : ofGrp a = ⟨Finsupp.single (.grp a) 1⟩ := rfl

theorem dualityElem_def : (dualityElem : TambaraYamagamiRing A) = ⟨Finsupp.single .duality 1⟩ := rfl

@[simp, grind =] theorem ofGrp_coeff_grp [DecidableEq A] (a b : A) :
    (ofGrp a).coeff (.grp b) = if a = b then 1 else 0 := by simp [ofGrp, Finsupp.single_apply]

@[simp, grind =] theorem ofGrp_coeff_duality (a : A) :
    (ofGrp a).coeff .duality = 0 := by simp [ofGrp]

@[simp, grind =] theorem dualityElem_coeff_grp (a : A) :
    (dualityElem : TambaraYamagamiRing A).coeff (.grp a) = 0 := by simp [dualityElem]

@[simp, grind =] theorem dualityElem_coeff_duality :
    (dualityElem : TambaraYamagamiRing A).coeff .duality = 1 := by simp [dualityElem]

/-- Multiplicative identity `1 = [grp 0]` of `TambaraYamagamiRing A`. -/
noncomputable instance instOne [Zero A] : One (TambaraYamagamiRing A) := ⟨ofGrp 0⟩

theorem one_def [Zero A] : (1 : TambaraYamagamiRing A) = ofGrp 0 := rfl

/-- The identity grade `0 : A` maps to `1` in `TambaraYamagamiRing A`. -/
@[simp, grind =] theorem ofGrp_zero [Zero A] : ofGrp (0 : A) = 1 := rfl

@[simp] theorem one_coeff_grp [Zero A] [DecidableEq A] (a : A) :
    (1 : TambaraYamagamiRing A).coeff (.grp a) = if 0 = a then 1 else 0 := ofGrp_coeff_grp 0 a

@[simp] theorem one_coeff_duality [Zero A] :
    (1 : TambaraYamagamiRing A).coeff .duality = 0 := ofGrp_coeff_duality 0

/-- Fusion product on `TambaraYamagamiRing A`. -/
instance instMul [AddCommGroup A] [Fintype A] : Mul (TambaraYamagamiRing A) where
  mul x y :=
    ⟨fun
      | .grp c => (∑ a : A, x.coeff (.grp a) * y.coeff (.grp (c - a))) +
          x.coeff .duality * y.coeff .duality
      | .duality => (∑ a : A, x.coeff (.grp a)) * y.coeff .duality +
          x.coeff .duality * (∑ a : A, y.coeff (.grp a))⟩

@[simp, grind =] theorem mul_coeff_grp [AddCommGroup A] [Fintype A]
    (x y : TambaraYamagamiRing A) (c : A) :
    (x * y).coeff (.grp c) = (∑ a : A, x.coeff (.grp a) * y.coeff (.grp (c - a))) +
      x.coeff .duality * y.coeff .duality := rfl

@[simp, grind =] theorem mul_coeff_duality [AddCommGroup A] [Fintype A]
    (x y : TambaraYamagamiRing A) :
    (x * y).coeff .duality = (∑ a : A, x.coeff (.grp a)) * y.coeff .duality +
      x.coeff .duality * (∑ a : A, y.coeff (.grp a)) := rfl

/-- Convolution expansion of `(x * y).coeff z` against `tambaraYamagamiFusion`. -/
theorem mul_coeff_eq_sum_fusion [AddCommGroup A] [Fintype A] [DecidableEq A]
    (x y : TambaraYamagamiRing A) (z : TambaraYamagamiObj A) :
    (x * y).coeff z = ∑ u : TambaraYamagamiObj A, ∑ v : TambaraYamagamiObj A,
      (tambaraYamagamiFusion u v z : ℤ) * x.coeff u * y.coeff v := by
  cases z with
  | grp c =>
    simp only [mul_coeff_grp, sum_tambaraYamagamiObj, tambaraYamagamiFusion_grp_grp_grp,
      tambaraYamagamiFusion_grp_duality_grp, tambaraYamagamiFusion_duality_grp_grp,
      tambaraYamagamiFusion_duality_duality_grp, Nat.cast_zero, zero_mul, add_zero, zero_add,
      Finset.sum_const_zero, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (c - a)]
    · simp
    · intro b _ hb
      have hne : a + b ≠ c := fun h ↦ hb (eq_sub_of_add_eq' h)
      simp [hne]
    · simp
  | duality => simp [sum_tambaraYamagamiObj, Finset.sum_mul, Finset.mul_sum, add_comm]

private lemma sum_grp_conv_comm [AddCommGroup A] [Fintype A] (f g : A → ℤ) (c : A) :
    ∑ a : A, f a * g (c - a) = ∑ b : A, g b * f (c - b) := by
  rw [← Equiv.sum_comp (Equiv.subLeft c)]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [mul_comm]

private lemma sum_grp_conv_assoc [AddCommGroup A] [Fintype A] (f g h : A → ℤ) (d : A) :
    ∑ b : A, (∑ a : A, f a * g (b - a)) * h (d - b) =
      ∑ a : A, f a * ∑ c : A, g c * h (d - a - c) := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight a)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hd : d - (c + a) = d - a - c := by abel
  simp [hd, mul_assoc]

private lemma sum_grp_conv_total {R : Type*} [AddCommGroup A] [Fintype A] [CommRing R]
    (f g : A → R) :
    ∑ b : A, ∑ a : A, f a * g (b - a) = (∑ a : A, f a) * (∑ b : A, g b) := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight a)]
  simp

/-- Commutative Grothendieck ring structure on `TambaraYamagamiRing A`. -/
noncomputable instance instCommRing [AddCommGroup A] [Fintype A] :
    CommRing (TambaraYamagamiRing A) where
  left_distrib x y z := by ext u; cases u <;> simp [mul_add, Finset.sum_add_distrib] <;> ring
  right_distrib x y z := by ext u; cases u <;> simp [add_mul, Finset.sum_add_distrib] <;> ring
  zero_mul x := by ext u; cases u <;> simp
  mul_zero x := by ext u; cases u <;> simp
  mul_assoc x y z := by
    ext u; cases u with
    | grp d =>
      simp only [mul_coeff_grp, mul_coeff_duality, add_mul, mul_add, Finset.sum_add_distrib]
      rw [sum_grp_conv_assoc (fun a ↦ x.coeff (.grp a)) (fun b ↦ y.coeff (.grp b))
        (fun c ↦ z.coeff (.grp c)) d]
      have h1 : ∑ a : A, x.coeff .duality * y.coeff .duality * z.coeff (.grp (d - a)) =
          x.coeff .duality * y.coeff .duality * ∑ a : A, z.coeff (.grp a) := by
        rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.subLeft d)]; simp
      have h2 : ∑ a : A, x.coeff (.grp a) * (y.coeff .duality * z.coeff .duality) =
          (∑ a : A, x.coeff (.grp a)) * y.coeff .duality * z.coeff .duality := by
        rw [← Finset.sum_mul, mul_assoc]
      rw [h1, h2]; ring
    | duality =>
      simp only [mul_coeff_duality, mul_coeff_grp, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [sum_grp_conv_total (fun a ↦ x.coeff (.grp a)) (fun b ↦ y.coeff (.grp b)),
        sum_grp_conv_total (fun b ↦ y.coeff (.grp b)) (fun c ↦ z.coeff (.grp c))]
      ring
  one_mul x := by
    classical
    ext u; cases u <;> simp
  mul_comm x y := by
    ext u; cases u with
    | grp c =>
      simp only [mul_coeff_grp]
      rw [sum_grp_conv_comm (fun a ↦ x.coeff (.grp a)) (fun b ↦ y.coeff (.grp b)) c,
        mul_comm (x.coeff .duality)]
    | duality => simp only [mul_coeff_duality]; ring
  mul_one x := by
    classical
    ext u; cases u with
    | grp c =>
      simp only [mul_coeff_grp, one_coeff_grp, one_coeff_duality, mul_zero, add_zero]
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ ha
        have hne : (0 : A) ≠ c - a := fun h ↦ ha (sub_eq_zero.mp h.symm).symm
        simp [hne]
      · simp
    | duality => simp

/-- Group-like multiplication law `[grp a] * [grp b] = [grp (a + b)]` in `TambaraYamagamiRing A`. -/
@[simp, grind =] theorem ofGrp_mul_ofGrp [AddCommGroup A] [Fintype A] (a b : A) :
    ofGrp a * ofGrp b = ofGrp (a + b) := by
  classical
  ext u; cases u with
  | grp c =>
    simp only [mul_coeff_grp, ofGrp_coeff_grp, ofGrp_coeff_duality, mul_zero, add_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases h : a + b = c
    · subst h; simp
    · have hne : b ≠ c - a := fun hb ↦ h (by rw [hb]; abel)
      simp [h, hne]
  | duality => simp

/-- Left absorption `[grp a] * [duality] = [duality]` in `TambaraYamagamiRing A`. -/
@[simp, grind =] theorem ofGrp_mul_dualityElem [AddCommGroup A] [Fintype A] (a : A) :
    ofGrp a * dualityElem = dualityElem := by
  classical
  ext u; cases u <;> simp

/-- Right absorption `[duality] * [grp a] = [duality]` in `TambaraYamagamiRing A`. -/
@[simp, grind =] theorem dualityElem_mul_ofGrp [AddCommGroup A] [Fintype A] (a : A) :
    dualityElem * ofGrp a = dualityElem := by
  rw [mul_comm, ofGrp_mul_dualityElem]

/-- Self-duality fusion law `[duality] ^ 2 = ∑ a : A, [grp a]` in `TambaraYamagamiRing A`. -/
@[simp, grind =] theorem dualityElem_sq [AddCommGroup A] [Fintype A] :
    (dualityElem : TambaraYamagamiRing A) ^ 2 = ∑ a : A, ofGrp a := by
  classical
  rw [sq]; ext u; cases u <;> simp

/-- Basis expansion of any element `x : TambaraYamagamiRing A`. -/
theorem eq_sum_ofGrp_add_dualityElem [AddCommGroup A] [Fintype A] (x : TambaraYamagamiRing A) :
    x = (∑ a : A, x.coeff (.grp a) • ofGrp a) + x.coeff .duality • dualityElem := by
  classical
  ext u; cases u with
  | grp c =>
    simp only [add_coeff, sum_coeff, zsmul_coeff, ofGrp_coeff_grp, dualityElem_coeff_grp,
      smul_eq_mul, mul_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  | duality =>
    simp only [add_coeff, sum_coeff, zsmul_coeff, ofGrp_coeff_duality, dualityElem_coeff_duality,
      smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, mul_one]

end RingStructure

end TambaraYamagamiRing

section QuantumDimension

/-- Quantum dimension of each simple object in `TambaraYamagamiObj A`: `1` on invertible grades and
`√|A|` on `duality`. -/
noncomputable def tambaraYamagamiQDim (A : Type*) [Fintype A] : TambaraYamagamiObj A → ℝ
  | .grp _ => 1
  | .duality => Real.sqrt (Fintype.card A)

theorem tambaraYamagamiQDim_def (A : Type*) [Fintype A] (x : TambaraYamagamiObj A) :
    tambaraYamagamiQDim A x =
      match x with | .grp _ => 1 | .duality => Real.sqrt (Fintype.card A) := rfl

@[simp, grind =] theorem tambaraYamagamiQDim_grp {A : Type*} [Fintype A] (a : A) :
    tambaraYamagamiQDim A (.grp a) = 1 := rfl

@[simp, grind =] theorem tambaraYamagamiQDim_duality (A : Type*) [Fintype A] :
    tambaraYamagamiQDim A .duality = Real.sqrt (Fintype.card A) := rfl

/-- The global dimension of `TambaraYamagamiObj A` equals `2 * |A|`. -/
theorem sum_sq_tambaraYamagamiQDim (A : Type*) [Fintype A] :
    ∑ x : TambaraYamagamiObj A, (tambaraYamagamiQDim A x) ^ 2 = 2 * (Fintype.card A : ℝ) := by
  rw [sum_tambaraYamagamiObj]
  simp only [tambaraYamagamiQDim_grp, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, tambaraYamagamiQDim_duality, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- Quantum dimension ring homomorphism `TambaraYamagamiRing A →+* ℝ` sending `[grp a] ↦ 1` and
`[duality] ↦ √|A|`. -/
noncomputable def tambaraYamagamiQDimHom (A : Type*) [AddCommGroup A] [Fintype A] :
    TambaraYamagamiRing A →+* ℝ where
  toFun x := ∑ u : TambaraYamagamiObj A, (x.coeff u : ℝ) * tambaraYamagamiQDim A u
  map_one' := by classical simp [sum_tambaraYamagamiObj]
  map_mul' x y := by
    rw [sum_tambaraYamagamiObj, sum_tambaraYamagamiObj, sum_tambaraYamagamiObj]
    simp only [TambaraYamagamiRing.mul_coeff_grp, TambaraYamagamiRing.mul_coeff_duality,
      tambaraYamagamiQDim_grp, tambaraYamagamiQDim_duality, mul_one, Int.cast_add, Int.cast_mul,
      Int.cast_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hconv :
        ∑ c : A, ∑ a : A, (x.coeff (.grp a) : ℝ) * (y.coeff (.grp (c - a)) : ℝ) =
          (∑ a : A, (x.coeff (.grp a) : ℝ)) * (∑ b : A, (y.coeff (.grp b) : ℝ)) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight a)]; simp
    have hsq : (Fintype.card A : ℝ) * ((x.coeff .duality : ℝ) * (y.coeff .duality : ℝ)) =
        (Real.sqrt (Fintype.card A) * Real.sqrt (Fintype.card A)) *
          ((x.coeff .duality : ℝ) * (y.coeff .duality : ℝ)) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [hconv, hsq]
    ring
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem tambaraYamagamiQDimHom_apply {A : Type*} [AddCommGroup A] [Fintype A]
    (x : TambaraYamagamiRing A) :
    tambaraYamagamiQDimHom A x =
      ∑ u : TambaraYamagamiObj A, (x.coeff u : ℝ) * tambaraYamagamiQDim A u := rfl

@[simp, grind =] theorem tambaraYamagamiQDimHom_ofGrp {A : Type*} [AddCommGroup A] [Fintype A]
    (a : A) : tambaraYamagamiQDimHom A (.ofGrp a) = 1 := by
  classical simp [tambaraYamagamiQDimHom_apply, sum_tambaraYamagamiObj]

@[simp, grind =] theorem tambaraYamagamiQDimHom_dualityElem (A : Type*) [AddCommGroup A]
    [Fintype A] : tambaraYamagamiQDimHom A .dualityElem = Real.sqrt (Fintype.card A) := by
  simp [tambaraYamagamiQDimHom_apply, sum_tambaraYamagamiObj]

end QuantumDimension

/-! ### 3. Symmetric non-degenerate bicharacters and Fourier orthogonality -/

/-- A symmetric bicharacter `χ : A → A → kˣ` on an additive commutative group `A` with values in
the units of a commutative monoid `k`. -/
class IsSymmetricBicharacter {A k : Type*} [AddCommGroup A] [CommMonoid k]
    (χ : A → A → kˣ) : Prop where
  /-- Multiplicativity in the left argument. -/
  map_add_left : ∀ a₁ a₂ b, χ (a₁ + a₂) b = χ a₁ b * χ a₂ b
  /-- Multiplicativity in the right argument. -/
  map_add_right : ∀ a b₁ b₂, χ a (b₁ + b₂) = χ a b₁ * χ a b₂
  /-- Symmetry `χ a b = χ b a`. -/
  symm : ∀ a b, χ a b = χ b a

/-- A symmetric bicharacter `χ : A → A → kˣ` is non-degenerate if its radical vanishes. -/
class IsNondegenerateBicharacter {A k : Type*} [AddCommGroup A] [CommMonoid k]
    (χ : A → A → kˣ) : Prop extends IsSymmetricBicharacter χ where
  /-- Only `0 : A` pairs trivially with every element of `A`. -/
  eq_zero_of_forall_eq_one : ∀ a, (∀ b, χ a b = 1) → a = 0

section BicharacterLemmas

variable {A k : Type*} [AddCommGroup A] [CommMonoid k] {χ : A → A → kˣ}

@[simp, grind =] theorem isSymmetricBicharacter_iff :
    IsSymmetricBicharacter χ ↔
      (∀ a₁ a₂ b, χ (a₁ + a₂) b = χ a₁ b * χ a₂ b) ∧
        (∀ a b₁ b₂, χ a (b₁ + b₂) = χ a b₁ * χ a b₂) ∧ (∀ a b, χ a b = χ b a) :=
  ⟨fun h ↦ ⟨h.map_add_left, h.map_add_right, h.symm⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

@[simp, grind =] theorem isNondegenerateBicharacter_iff :
    IsNondegenerateBicharacter χ ↔
      IsSymmetricBicharacter χ ∧ ∀ a, (∀ b, χ a b = 1) → a = 0 :=
  ⟨fun h ↦ ⟨h.toIsSymmetricBicharacter, h.eq_zero_of_forall_eq_one⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsSymmetricBicharacter := h₁, eq_zero_of_forall_eq_one := h₂ }⟩

namespace IsSymmetricBicharacter

/-- A symmetric bicharacter evaluates to `1` at `0` in its left argument. -/
theorem map_zero_left [IsSymmetricBicharacter χ] (b : A) : χ 0 b = 1 :=
  mul_left_cancel (a := χ 0 b) <| by rw [← map_add_left (χ := χ) 0 0 b, zero_add, mul_one]

/-- A symmetric bicharacter evaluates to `1` at `0` in its right argument. -/
theorem map_zero_right [IsSymmetricBicharacter χ] (a : A) : χ a 0 = 1 := by
  rw [symm (χ := χ) a 0, map_zero_left (χ := χ)]

/-- A symmetric bicharacter inverts values under negation in its left argument. -/
theorem map_neg_left [IsSymmetricBicharacter χ] (a b : A) : χ (-a) b = (χ a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← map_add_left (χ := χ) (-a) a b, neg_add_cancel, map_zero_left (χ := χ)]

/-- A symmetric bicharacter inverts values under negation in its right argument. -/
theorem map_neg_right [IsSymmetricBicharacter χ] (a b : A) : χ a (-b) = (χ a b)⁻¹ := by
  rw [symm (χ := χ) a (-b), map_neg_left (χ := χ), symm (χ := χ) b a]

theorem map_sub_left [IsSymmetricBicharacter χ] (a₁ a₂ b : A) :
    χ (a₁ - a₂) b = χ a₁ b * (χ a₂ b)⁻¹ := by
  rw [sub_eq_add_neg, map_add_left (χ := χ), map_neg_left (χ := χ)]

theorem map_sub_right [IsSymmetricBicharacter χ] (a b₁ b₂ : A) :
    χ a (b₁ - b₂) = χ a b₁ * (χ a b₂)⁻¹ := by
  rw [sub_eq_add_neg, map_add_right (χ := χ), map_neg_right (χ := χ)]

end IsSymmetricBicharacter

theorem IsNondegenerateBicharacter.eq_zero_of_forall_eq_one_right
    [IsNondegenerateBicharacter χ] (b : A) (hb : ∀ a, χ a b = 1) : b = 0 :=
  IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ := χ) b fun a ↦ by
    rw [IsSymmetricBicharacter.symm (χ := χ) b a, hb a]

end BicharacterLemmas

section BicharacterOrthogonality

variable {A k : Type*} [AddCommGroup A] [Fintype A] [Field k] {χ : A → A → kˣ}

/-- Character sum orthogonality for a symmetric non-degenerate bicharacter over a field. -/
theorem sum_bicharacter_eq_ite [DecidableEq A] [IsNondegenerateBicharacter χ] (a : A) :
    ∑ b : A, ((χ a b : kˣ) : k) = if a = 0 then (Fintype.card A : k) else 0 := by
  split_ifs with ha
  · subst ha; simp [IsSymmetricBicharacter.map_zero_left (χ := χ)]
  · have hex : ∃ b₀ : A, χ a b₀ ≠ 1 := by
      by_contra! hall
      exact ha (IsNondegenerateBicharacter.eq_zero_of_forall_eq_one a hall)
    rcases hex with ⟨b₀, hb₀⟩
    have hshift : ∑ b : A, ((χ a b : kˣ) : k) =
        ((χ a b₀ : kˣ) : k) * ∑ b : A, ((χ a b : kˣ) : k) := by
      nth_rw 1 [← Equiv.sum_comp (Equiv.addRight b₀)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change ((χ a (b + b₀) : kˣ) : k) = ((χ a b₀ : kˣ) : k) * ((χ a b : kˣ) : k)
      rw [IsSymmetricBicharacter.map_add_right (χ := χ), Units.val_mul, mul_comm]
    have hzero : (((χ a b₀ : kˣ) : k) - 1) * ∑ b : A, ((χ a b : kˣ) : k) = 0 := by
      linear_combination hshift.symm
    have hne : ((χ a b₀ : kˣ) : k) - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hb₀ (Units.ext (by simpa using h))
    exact (mul_eq_zero.mp hzero).resolve_left hne

/-- Left-summed character orthogonality `∑ b : A, χ b a = |A| * δ_{a, 0}`. -/
theorem sum_bicharacter_left_eq_ite [DecidableEq A] [IsNondegenerateBicharacter χ] (a : A) :
    ∑ b : A, ((χ b a : kˣ) : k) = if a = 0 then (Fintype.card A : k) else 0 := by
  simp_rw [IsSymmetricBicharacter.symm (χ := χ) _ a]
  exact sum_bicharacter_eq_ite a

/-- A Tambara–Yamagami parameter pair `(χ, τ)` over a finite additive commutative group `A` and
field `k` consists of a symmetric non-degenerate bicharacter `χ` and a scalar `τ` satisfying
`|A| * τ ^ 2 = 1`. -/
class IsTambaraYamagamiPair (χ : A → A → kˣ) (τ : k) : Prop extends
    IsNondegenerateBicharacter χ where
  /-- Normalization condition `|A| * τ ^ 2 = 1`. -/
  card_mul_sq : (Fintype.card A : k) * τ ^ 2 = 1

@[simp, grind =] theorem isTambaraYamagamiPair_iff {τ : k} :
    IsTambaraYamagamiPair χ τ ↔
      IsNondegenerateBicharacter χ ∧ (Fintype.card A : k) * τ ^ 2 = 1 :=
  ⟨fun h ↦ ⟨h.toIsNondegenerateBicharacter, h.card_mul_sq⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsNondegenerateBicharacter := h₁, card_mul_sq := h₂ }⟩

theorem IsTambaraYamagamiPair.tau_ne_zero {τ : k} [IsTambaraYamagamiPair χ τ] : τ ≠ 0 := by
  intro hτ; have h := IsTambaraYamagamiPair.card_mul_sq (χ := χ) (τ := τ); simp [hτ] at h

theorem IsTambaraYamagamiPair.card_ne_zero {τ : k} [IsTambaraYamagamiPair χ τ] :
    (Fintype.card A : k) ≠ 0 := by
  intro hc; have h := IsTambaraYamagamiPair.card_mul_sq (χ := χ) (τ := τ); simp [hc] at h

end BicharacterOrthogonality

/-! ### 4. Moore–Seiberg `F`-symbols, pentagon equivalence, and gauge invariance -/

section FSymbolDefs

variable {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]

/-- Normalized Moore–Seiberg `F`-matrix `[F^{x₁, x₂, x₃}_{x₄}]_{p, q}` of the Tambara–Yamagami
associator attached to `(χ, τ)`. Vanishes outside fusion-admissible `6`-tuples. -/
def tambaraYamagamiFSymbol (χ : A → A → kˣ) (τ : k)
    (x₁ x₂ x₃ x₄ p q : TambaraYamagamiObj A) : k :=
  if tambaraYamagamiFusion x₁ x₂ p ≠ 0 ∧ tambaraYamagamiFusion p x₃ x₄ ≠ 0 ∧
      tambaraYamagamiFusion x₂ x₃ q ≠ 0 ∧ tambaraYamagamiFusion x₁ q x₄ ≠ 0 then
    match x₁, x₂, x₃, x₄, p, q with
    | .grp a, .duality, .grp b, .duality, .duality, .duality => ((χ a b : kˣ) : k)
    | .duality, .grp a, .duality, .grp b, .duality, .duality => ((χ a b : kˣ) : k)
    | .duality, .duality, .duality, .duality, .grp e, .grp m => τ * (((χ e m)⁻¹ : kˣ) : k)
    | _, _, _, _, _, _ => 1
  else 0

theorem tambaraYamagamiFSymbol_def (χ : A → A → kˣ) (τ : k)
    (x₁ x₂ x₃ x₄ p q : TambaraYamagamiObj A) :
    tambaraYamagamiFSymbol χ τ x₁ x₂ x₃ x₄ p q =
      if tambaraYamagamiFusion x₁ x₂ p ≠ 0 ∧ tambaraYamagamiFusion p x₃ x₄ ≠ 0 ∧
          tambaraYamagamiFusion x₂ x₃ q ≠ 0 ∧ tambaraYamagamiFusion x₁ q x₄ ≠ 0 then
        match x₁, x₂, x₃, x₄, p, q with
        | .grp a, .duality, .grp b, .duality, .duality, .duality => ((χ a b : kˣ) : k)
        | .duality, .grp a, .duality, .grp b, .duality, .duality => ((χ a b : kˣ) : k)
        | .duality, .duality, .duality, .duality, .grp e, .grp m => τ * (((χ e m)⁻¹ : kˣ) : k)
        | _, _, _, _, _, _ => 1
      else 0 := rfl

theorem tambaraYamagamiFSymbol_eq_zero_of_fusion_eq_zero (χ : A → A → kˣ) (τ : k)
    {x₁ x₂ x₃ x₄ p q : TambaraYamagamiObj A}
    (h : tambaraYamagamiFusion x₁ x₂ p = 0 ∨ tambaraYamagamiFusion p x₃ x₄ = 0 ∨
      tambaraYamagamiFusion x₂ x₃ q = 0 ∨ tambaraYamagamiFusion x₁ q x₄ = 0) :
    tambaraYamagamiFSymbol χ τ x₁ x₂ x₃ x₄ p q = 0 := by
  rcases h with h₁ | h₂ | h₃ | h₄
  · simp [tambaraYamagamiFSymbol, h₁]
  · simp [tambaraYamagamiFSymbol, h₂]
  · simp [tambaraYamagamiFSymbol, h₃]
  · simp [tambaraYamagamiFSymbol, h₄]

@[simp, grind =] theorem tambaraYamagamiFSymbol_grp_duality_grp_duality
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    tambaraYamagamiFSymbol χ τ (.grp a) .duality (.grp b) .duality .duality .duality =
      ((χ a b : kˣ) : k) := by simp [tambaraYamagamiFSymbol]

@[simp, grind =] theorem tambaraYamagamiFSymbol_duality_grp_duality_grp
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    tambaraYamagamiFSymbol χ τ .duality (.grp a) .duality (.grp b) .duality .duality =
      ((χ a b : kˣ) : k) := by simp [tambaraYamagamiFSymbol]

@[simp, grind =] theorem tambaraYamagamiFSymbol_duality_four_grp_grp
    (χ : A → A → kˣ) (τ : k) (e m : A) :
    tambaraYamagamiFSymbol χ τ .duality .duality .duality .duality (.grp e) (.grp m) =
      τ * (((χ e m)⁻¹ : kˣ) : k) := by simp [tambaraYamagamiFSymbol]

@[simp, grind =] theorem tambaraYamagamiFSymbol_duality_four_grp_duality
    (χ : A → A → kˣ) (τ : k) (e : A) :
    tambaraYamagamiFSymbol χ τ .duality .duality .duality .duality (.grp e) .duality = 0 := by
  simp [tambaraYamagamiFSymbol]

@[simp, grind =] theorem tambaraYamagamiFSymbol_duality_four_duality
    (χ : A → A → kˣ) (τ : k) (q : TambaraYamagamiObj A) :
    tambaraYamagamiFSymbol χ τ .duality .duality .duality .duality .duality q = 0 := by
  simp [tambaraYamagamiFSymbol]

@[simp, grind =] theorem tambaraYamagamiFSymbol_grp_grp_grp
    (χ : A → A → kˣ) (τ : k) (a b c : A) :
    tambaraYamagamiFSymbol χ τ (.grp a) (.grp b) (.grp c) (.grp (a + b + c))
      (.grp (a + b)) (.grp (b + c)) = 1 := by simp [tambaraYamagamiFSymbol, add_assoc]

@[simp, grind =] theorem tambaraYamagamiFSymbol_grp_grp_duality
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    tambaraYamagamiFSymbol χ τ (.grp a) (.grp b) .duality .duality (.grp (a + b)) .duality = 1 := by
  simp [tambaraYamagamiFSymbol]

@[simp, grind =] theorem tambaraYamagamiFSymbol_duality_grp_grp
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    tambaraYamagamiFSymbol χ τ .duality (.grp a) (.grp b) .duality .duality (.grp (a + b)) = 1 := by
  simp [tambaraYamagamiFSymbol]

@[simp, grind =] theorem tambaraYamagamiFSymbol_grp_duality_duality_grp
    (χ : A → A → kˣ) (τ : k) (a c : A) :
    tambaraYamagamiFSymbol χ τ (.grp a) .duality .duality (.grp c) .duality (.grp (c - a)) = 1 := by
  simp [tambaraYamagamiFSymbol]

@[simp, grind =] theorem tambaraYamagamiFSymbol_duality_duality_grp_grp
    (χ : A → A → kˣ) (τ : k) (a c : A) :
    tambaraYamagamiFSymbol χ τ .duality .duality (.grp a) (.grp c) (.grp (c - a)) .duality = 1 := by
  simp [tambaraYamagamiFSymbol]

end FSymbolDefs

section PentagonAndGauge

/-- General Moore–Seiberg pentagon coherence equation for a fusion multiplicity tensor `fus` and
`6`-index `F`-symbol `F` over a finite simple-object index set `I`. -/
def SatisfiesPentagon {I k : Type*} [Fintype I] [CommSemiring k]
    (fus : I → I → I → ℕ) (F : I → I → I → I → I → I → k) : Prop :=
  ∀ x₁ x₂ x₃ x₄ x₅ p q r t : I,
    fus x₁ x₂ p ≠ 0 → fus p x₃ q ≠ 0 → fus q x₄ x₅ ≠ 0 →
    fus x₃ x₄ r ≠ 0 → fus x₂ r t ≠ 0 → fus x₁ t x₅ ≠ 0 →
    F p x₃ x₄ x₅ q r * F x₁ x₂ r x₅ p t =
      ∑ u : I, F x₁ x₂ x₃ q p u * F x₁ u x₄ x₅ q t * F x₂ x₃ x₄ t u r

@[simp, grind =] theorem satisfiesPentagon_iff {I k : Type*} [Fintype I] [CommSemiring k]
    {fus : I → I → I → ℕ} {F : I → I → I → I → I → I → k} :
    SatisfiesPentagon fus F ↔
      ∀ x₁ x₂ x₃ x₄ x₅ p q r t : I,
        fus x₁ x₂ p ≠ 0 → fus p x₃ q ≠ 0 → fus q x₄ x₅ ≠ 0 →
        fus x₃ x₄ r ≠ 0 → fus x₂ r t ≠ 0 → fus x₁ t x₅ ≠ 0 →
        F p x₃ x₄ x₅ q r * F x₁ x₂ r x₅ p t =
          ∑ u : I, F x₁ x₂ x₃ q p u * F x₁ u x₄ x₅ q t * F x₂ x₃ x₄ t u r := Iff.rfl

/-- Trivalent vertex basis gauge transformation of a `6`-index `F`-symbol `F` by a unit-valued
rescaling `u : I → I → I → kˣ`. -/
def gaugeTransformFSymbol {I k : Type*} [CommRing k] (u : I → I → I → kˣ)
    (F : I → I → I → I → I → I → k) (x₁ x₂ x₃ x₄ p q : I) : k :=
  (((u x₁ x₂ p * u p x₃ x₄ * (u x₂ x₃ q * u x₁ q x₄)⁻¹ : kˣ) : k)) * F x₁ x₂ x₃ x₄ p q

theorem gaugeTransformFSymbol_def {I k : Type*} [CommRing k] (u : I → I → I → kˣ)
    (F : I → I → I → I → I → I → k) (x₁ x₂ x₃ x₄ p q : I) :
    gaugeTransformFSymbol u F x₁ x₂ x₃ x₄ p q =
      (((u x₁ x₂ p * u p x₃ x₄ * (u x₂ x₃ q * u x₁ q x₄)⁻¹ : kˣ) : k)) * F x₁ x₂ x₃ x₄ p q := rfl

@[simp, grind =] theorem gaugeTransformFSymbol_apply {I k : Type*} [CommRing k]
    (u : I → I → I → kˣ) (F : I → I → I → I → I → I → k) (x₁ x₂ x₃ x₄ p q : I) :
    gaugeTransformFSymbol u F x₁ x₂ x₃ x₄ p q =
      (((u x₁ x₂ p * u p x₃ x₄ * (u x₂ x₃ q * u x₁ q x₄)⁻¹ : kˣ) : k)) * F x₁ x₂ x₃ x₄ p q := rfl

private lemma satisfiesPentagon_gaugeTransform_imp {I k : Type*} [Fintype I] [CommRing k]
    {fus : I → I → I → ℕ} (u : I → I → I → kˣ) {F : I → I → I → I → I → I → k}
    (hF : SatisfiesPentagon fus F) : SatisfiesPentagon fus (gaugeTransformFSymbol u F) := by
  let g : I → I → I → I → I → I → kˣ := fun x₁ x₂ x₃ x₄ p q ↦
    u x₁ x₂ p * u p x₃ x₄ * (u x₂ x₃ q * u x₁ q x₄)⁻¹
  have hg : ∀ x₁ x₂ x₃ x₄ p q, gaugeTransformFSymbol u F x₁ x₂ x₃ x₄ p q =
      ((g x₁ x₂ x₃ x₄ p q : kˣ) : k) * F x₁ x₂ x₃ x₄ p q := fun _ _ _ _ _ _ ↦ rfl
  intro x₁ x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht htx₅
  simp_rw [hg]
  have hp_eq := congrArg (fun z : k ↦ ((g p x₃ x₄ x₅ q r * g x₁ x₂ r x₅ p t : kˣ) : k) * z)
    (hF x₁ x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht htx₅)
  have hLHS : ((g p x₃ x₄ x₅ q r : kˣ) : k) * F p x₃ x₄ x₅ q r *
      (((g x₁ x₂ r x₅ p t : kˣ) : k) * F x₁ x₂ r x₅ p t) =
      ((g p x₃ x₄ x₅ q r * g x₁ x₂ r x₅ p t : kˣ) : k) *
        (F p x₃ x₄ x₅ q r * F x₁ x₂ r x₅ p t) := by simp only [Units.val_mul]; ring
  rw [hLHS, hp_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hkey : g p x₃ x₄ x₅ q r * g x₁ x₂ r x₅ p t =
      g x₁ x₂ x₃ q p v * g x₁ v x₄ x₅ q t * g x₂ x₃ x₄ t v r :=
    Additive.ofMul.injective (by simp only [g, ofMul_mul, ofMul_inv]; abel)
  rw [hkey]
  simp only [Units.val_mul]
  ring

/-- Any trivalent vertex gauge transformation `u : I → I → I → kˣ` preserves `SatisfiesPentagon`. -/
theorem satisfiesPentagon_gaugeTransformFSymbol_iff {I k : Type*} [Fintype I] [CommRing k]
    (fus : I → I → I → ℕ) (u : I → I → I → kˣ) (F : I → I → I → I → I → I → k) :
    SatisfiesPentagon fus (gaugeTransformFSymbol u F) ↔ SatisfiesPentagon fus F := by
  refine ⟨fun h ↦ ?_, satisfiesPentagon_gaugeTransform_imp u⟩
  have hinv := satisfiesPentagon_gaugeTransform_imp (fun x y z ↦ (u x y z)⁻¹) h
  have heq : gaugeTransformFSymbol (fun x y z ↦ (u x y z)⁻¹) (gaugeTransformFSymbol u F) = F := by
    funext x₁ x₂ x₃ x₄ p q
    have hu : (u x₁ x₂ p)⁻¹ * (u p x₃ x₄)⁻¹ * ((u x₂ x₃ q)⁻¹ * (u x₁ q x₄)⁻¹)⁻¹ *
        (u x₁ x₂ p * u p x₃ x₄ * (u x₂ x₃ q * u x₁ q x₄)⁻¹) = 1 :=
      Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel)
    calc
      gaugeTransformFSymbol (fun x y z ↦ (u x y z)⁻¹) (gaugeTransformFSymbol u F) x₁ x₂ x₃ x₄ p q
        = ((((u x₁ x₂ p)⁻¹ * (u p x₃ x₄)⁻¹ * ((u x₂ x₃ q)⁻¹ * (u x₁ q x₄)⁻¹)⁻¹ *
            (u x₁ x₂ p * u p x₃ x₄ * (u x₂ x₃ q * u x₁ q x₄)⁻¹) : kˣ) : k)) *
            F x₁ x₂ x₃ x₄ p q := by
          simp only [gaugeTransformFSymbol_apply, Units.val_mul, mul_assoc]
      _ = F x₁ x₂ x₃ x₄ p q := by rw [hu, Units.val_one, one_mul]
  rwa [heq] at hinv

/-- Trivalent gauge invariance of the bicharacter sector `[F^{grp a, duality, grp b}_{duality}]`:
the gauge factor cancels identically for every `u`. -/
theorem gaugeTransformFSymbol_tambaraYamagami_grp_duality_grp
    {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]
    (u : TambaraYamagamiObj A → TambaraYamagamiObj A → TambaraYamagamiObj A → kˣ)
    (χ : A → A → kˣ) (τ : k) (a b : A) :
    gaugeTransformFSymbol u (tambaraYamagamiFSymbol χ τ)
      (.grp a) .duality (.grp b) .duality .duality .duality = ((χ a b : kˣ) : k) := by
  have hunit : u (.grp a) .duality .duality * u .duality (.grp b) .duality *
      (u .duality (.grp b) .duality * u (.grp a) .duality .duality)⁻¹ = 1 :=
    Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv, ofMul_one]; abel)
  rw [gaugeTransformFSymbol_apply, hunit, Units.val_one, one_mul,
    tambaraYamagamiFSymbol_grp_duality_grp_duality]

/-- Trivalent gauge invariance of `[F^{duality, duality, duality}_{duality}]_{grp 0, grp 0} = τ`
under any unit-normalized trivalent gauge `u` (`u (grp 0) D D = 1`, `u D (grp 0) D = 1`) and
`χ 0 0 = 1`. -/
theorem gaugeTransformFSymbol_tambaraYamagami_duality_zero
    {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]
    (u : TambaraYamagamiObj A → TambaraYamagamiObj A → TambaraYamagamiObj A → kˣ)
    (χ : A → A → kˣ) (τ : k)
    (huL : u (.grp 0) .duality .duality = 1) (huR : u .duality (.grp 0) .duality = 1)
    (hχ0 : χ 0 0 = 1) :
    gaugeTransformFSymbol u (tambaraYamagamiFSymbol χ τ)
      .duality .duality .duality .duality (.grp 0) (.grp 0) = τ := by
  simp [gaugeTransformFSymbol_apply, huL, huR, hχ0]

private lemma fusion_grp_grp_ne_zero {A : Type*} [AddGroup A] [DecidableEq A]
    {a b : A} {z : TambaraYamagamiObj A} :
    tambaraYamagamiFusion (.grp a) (.grp b) z ≠ 0 ↔ z = .grp (a + b) := by
  cases z <;> simp [eq_comm]

private lemma fusion_grp_duality_ne_zero {A : Type*} [AddGroup A] [DecidableEq A]
    {a : A} {z : TambaraYamagamiObj A} :
    tambaraYamagamiFusion (.grp a) .duality z ≠ 0 ↔ z = .duality := by cases z <;> simp

private lemma fusion_duality_grp_ne_zero {A : Type*} [AddGroup A] [DecidableEq A]
    {b : A} {z : TambaraYamagamiObj A} :
    tambaraYamagamiFusion .duality (.grp b) z ≠ 0 ↔ z = .duality := by cases z <;> simp

private lemma fusion_duality_duality_ne_zero {A : Type*} [AddGroup A] [DecidableEq A]
    {z : TambaraYamagamiObj A} :
    tambaraYamagamiFusion .duality .duality z ≠ 0 ↔ ∃ c : A, z = .grp c := by cases z <;> simp

private lemma grp_inj_eq {A : Type*} {a b : A}
    (h : (TambaraYamagamiObj.grp a) = .grp b) : a = b := by injection h

private lemma sum_ty_only_duality {A k : Type*} [Fintype A] [CommRing k]
    (f : TambaraYamagamiObj A → k) (hf : ∀ m : A, f (.grp m) = 0) :
    ∑ u : TambaraYamagamiObj A, f u = f .duality := by
  rw [sum_tambaraYamagamiObj, Finset.sum_eq_zero fun m _ ↦ hf m, zero_add]

private lemma sum_ty_only_grp {A k : Type*} [Fintype A] [CommRing k] (m₀ : A)
    (f : TambaraYamagamiObj A → k) (hd : f .duality = 0) (hm : ∀ m, m ≠ m₀ → f (.grp m) = 0) :
    ∑ u : TambaraYamagamiObj A, f u = f (.grp m₀) := by
  rw [sum_tambaraYamagamiObj, hd, add_zero, Finset.sum_eq_single m₀ (fun m _ h ↦ hm m h) (by simp)]

private lemma isTambaraYamagamiPair_of_pentagon {A k : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] [Field k] {χ : A → A → kˣ} {τ : k}
    (hnorm : ∀ a : A, χ 0 a = 1 ∧ χ a 0 = 1)
    (hpent : SatisfiesPentagon tambaraYamagamiFusion (tambaraYamagamiFSymbol χ τ)) :
    IsTambaraYamagamiPair χ τ := by
  have haddL : ∀ a₁ a₂ b : A, χ (a₁ + a₂) b = χ a₁ b * χ a₂ b := fun a₁ a₂ b ↦ by
    have hp := hpent (.grp a₁) (.grp a₂) .duality (.grp b) .duality
      (.grp (a₁ + a₂)) .duality .duality .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]] at hp
    exact Units.ext (by simpa using hp)
  have haddR : ∀ a b₁ b₂ : A, χ a (b₁ + b₂) = χ a b₁ * χ a b₂ := fun a b₁ b₂ ↦ by
    have hp := hpent (.grp a) .duality (.grp b₁) (.grp b₂) .duality
      .duality .duality (.grp (b₁ + b₂)) .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]] at hp
    exact Units.ext (by simpa using hp)
  have hsymm : ∀ a b : A, χ a b = χ b a := fun a b ↦ by
    have hp := hpent (.grp a) .duality (.grp b) .duality (.grp a)
      .duality .duality .duality (.grp 0)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]] at hp
    have hF1 : tambaraYamagamiFSymbol χ τ (.grp a) .duality .duality (.grp a)
        .duality (.grp 0) = 1 := by
      simpa using tambaraYamagamiFSymbol_grp_duality_duality_grp χ τ a a
    rw [tambaraYamagamiFSymbol_duality_grp_duality_grp, hF1,
      tambaraYamagamiFSymbol_grp_duality_grp_duality,
      tambaraYamagamiFSymbol_duality_grp_duality_grp, (hnorm b).2] at hp
    exact (Units.ext (by simpa using hp)).symm
  have hfour : ∀ c : A,
      (if (0 : A) = c then (1 : k) else 0) = τ ^ 2 * ∑ m : A, ((χ m c : kˣ) : k) := fun c ↦ by
    have hp := hpent .duality .duality .duality .duality (.grp c)
      (.grp 0) .duality (.grp 0) .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_tambaraYamagamiObj] at hp
    simp only [tambaraYamagamiFSymbol_duality_four_grp_duality, zero_mul, add_zero,
      tambaraYamagamiFSymbol_duality_four_grp_grp, tambaraYamagamiFSymbol_duality_grp_duality_grp,
      (hnorm _).1, (hnorm _).2, inv_one, Units.val_one, mul_one] at hp
    have hL : tambaraYamagamiFSymbol χ τ (.grp 0) .duality .duality (.grp c) .duality (.grp 0) *
        tambaraYamagamiFSymbol χ τ .duality .duality (.grp 0) (.grp c) (.grp 0) .duality =
        if (0 : A) = c then 1 else 0 := by
      by_cases hc : (0 : A) = c <;> simp [tambaraYamagamiFSymbol, hc]
    rw [hL] at hp; rw [hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hcard : (Fintype.card A : k) * τ ^ 2 = 1 := by
    have h0 := hfour 0
    simp only [↓reduceIte, (hnorm _).2, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h0
    linear_combination -h0
  refine { toIsSymmetricBicharacter := ⟨haddL, haddR, hsymm⟩, card_mul_sq := hcard,
           eq_zero_of_forall_eq_one := fun a ha ↦ ?_ }
  by_contra ha0
  have hc := hfour a
  have hma : ∀ m : A, ((χ m a : kˣ) : k) = 1 := fun m ↦ by rw [hsymm m a, ha m]; rfl
  simp only [Ne.symm ha0, ↓reduceIte, hma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hc
  rw [mul_comm, hcard] at hc
  exact zero_ne_one hc

private lemma pentagon_grp_left {A k : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [CommRing k] {χ : A → A → kˣ} [IsSymmetricBicharacter χ] (τ : k) (a : A)
    (x₂ x₃ x₄ x₅ p q r t : TambaraYamagamiObj A)
    (hp : tambaraYamagamiFusion (.grp a) x₂ p ≠ 0)
    (hq : tambaraYamagamiFusion p x₃ q ≠ 0) (hx₅ : tambaraYamagamiFusion q x₄ x₅ ≠ 0)
    (hr : tambaraYamagamiFusion x₃ x₄ r ≠ 0) (ht : tambaraYamagamiFusion x₂ r t ≠ 0)
    (htx₅ : tambaraYamagamiFusion (.grp a) t x₅ ≠ 0) :
    tambaraYamagamiFSymbol χ τ p x₃ x₄ x₅ q r * tambaraYamagamiFSymbol χ τ (.grp a) x₂ r x₅ p t =
      ∑ u : TambaraYamagamiObj A, tambaraYamagamiFSymbol χ τ (.grp a) x₂ x₃ q p u *
        tambaraYamagamiFSymbol χ τ (.grp a) u x₄ x₅ q t *
        tambaraYamagamiFSymbol χ τ x₂ x₃ x₄ t u r := by
  cases x₂ <;> cases x₃ <;> cases x₄
  · rename_i b c d
    rw [fusion_grp_grp_ne_zero] at hp hr; subst hp hr
    rw [fusion_grp_grp_ne_zero] at hq ht; subst hq ht
    rw [fusion_grp_grp_ne_zero] at hx₅; subst hx₅
    rw [sum_ty_only_grp (b + c) _ (by simp [tambaraYamagamiFSymbol]) fun m hm ↦ by
      simp [tambaraYamagamiFSymbol, Ne.symm hm]]
    have h1 : a + (b + (c + d)) = a + b + c + d := by abel
    have h2 : a + b + (c + d) = a + b + c + d := by abel
    have h3 : a + (b + c) = a + b + c := by abel
    have h4 : b + c + d = b + (c + d) := by abel
    simp [tambaraYamagamiFSymbol, h1, h2, h3, h4]
  · rename_i b c
    rw [fusion_grp_grp_ne_zero] at hp; subst hp
    rw [fusion_grp_grp_ne_zero] at hq; subst hq
    rw [fusion_grp_duality_ne_zero] at hx₅ hr; subst hx₅ hr
    rw [fusion_grp_duality_ne_zero] at ht; subst ht
    rw [sum_ty_only_grp (b + c) _ (by simp [tambaraYamagamiFSymbol]) fun m hm ↦ by
      simp [tambaraYamagamiFSymbol, Ne.symm hm]]
    simp [tambaraYamagamiFSymbol, add_assoc]
  · rename_i b d
    rw [fusion_grp_grp_ne_zero] at hp; subst hp
    rw [fusion_grp_duality_ne_zero] at hq; subst hq
    rw [fusion_duality_grp_ne_zero] at hx₅ hr; subst hx₅ hr
    rw [fusion_grp_duality_ne_zero] at ht; subst ht
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]]
    simp [IsSymmetricBicharacter.map_add_left (χ := χ)]
  · rename_i b
    rw [fusion_grp_grp_ne_zero] at hp; subst hp
    rw [fusion_grp_duality_ne_zero] at hq; subst hq
    rcases fusion_duality_duality_ne_zero.mp hx₅ with ⟨e, rfl⟩
    rcases fusion_duality_duality_ne_zero.mp hr with ⟨r₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at ht; subst ht
    have he := grp_inj_eq (fusion_grp_grp_ne_zero.mp htx₅); subst he
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]]
    have hab : a + b + r₀ = a + (b + r₀) := by abel
    simp [tambaraYamagamiFSymbol, hab]
  · rename_i c d
    rw [fusion_grp_duality_ne_zero] at hp; subst hp
    rw [fusion_duality_grp_ne_zero] at hq; subst hq
    rw [fusion_duality_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_grp_grp_ne_zero] at hr; subst hr
    rw [fusion_duality_grp_ne_zero] at ht; subst ht
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]]
    simp [IsSymmetricBicharacter.map_add_right (χ := χ)]
  · rename_i c
    rw [fusion_grp_duality_ne_zero] at hp; subst hp
    rw [fusion_duality_grp_ne_zero] at hq; subst hq
    rcases fusion_duality_duality_ne_zero.mp hx₅ with ⟨e, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hr; subst hr
    rcases fusion_duality_duality_ne_zero.mp ht with ⟨t₀, rfl⟩
    have he := grp_inj_eq (fusion_grp_grp_ne_zero.mp htx₅); subst he
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]]
    have hF1 : tambaraYamagamiFSymbol χ τ (.grp a) .duality .duality (.grp (a + t₀))
        .duality (.grp t₀) = 1 := by
      simpa using tambaraYamagamiFSymbol_grp_duality_duality_grp χ τ a (a + t₀)
    rw [tambaraYamagamiFSymbol_duality_grp_duality_grp, hF1,
      tambaraYamagamiFSymbol_grp_duality_grp_duality,
      tambaraYamagamiFSymbol_duality_grp_duality_grp, mul_one, mul_one,
      IsSymmetricBicharacter.symm (χ := χ) a c,
      ← Units.val_mul, ← IsSymmetricBicharacter.map_add_right (χ := χ)]
  · rename_i d
    rw [fusion_grp_duality_ne_zero] at hp; subst hp
    rcases fusion_duality_duality_ne_zero.mp hq with ⟨q₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_duality_grp_ne_zero] at hr; subst hr
    rcases fusion_duality_duality_ne_zero.mp ht with ⟨t₀, rfl⟩
    have hqt : t₀ = q₀ - a + d := by
      have h := grp_inj_eq (fusion_grp_grp_ne_zero.mp htx₅)
      have hs := eq_sub_of_add_eq' h.symm
      abel_nf at hs ⊢; exact hs
    subst hqt
    rw [sum_ty_only_grp (q₀ - a) _ (by simp [tambaraYamagamiFSymbol]) fun m hm ↦ by
      have hne : a + m ≠ q₀ := fun h ↦ hm (eq_sub_of_add_eq' h)
      have h0 : tambaraYamagamiFSymbol χ τ (.grp a) .duality .duality
          (.grp q₀) .duality (.grp m) = 0 := by simp [tambaraYamagamiFSymbol, hne]
      simp [h0]]
    have hqa : a + (q₀ - a) = q₀ := by abel
    have hqad : a + (q₀ - a + d) = q₀ + d := by abel
    simp [tambaraYamagamiFSymbol, hqa, hqad]
  · rw [fusion_grp_duality_ne_zero] at hp; subst hp
    rcases fusion_duality_duality_ne_zero.mp hq with ⟨q₀, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hx₅; subst hx₅
    rcases fusion_duality_duality_ne_zero.mp hr with ⟨r₀, rfl⟩
    rw [fusion_duality_grp_ne_zero] at ht; subst ht
    rw [sum_ty_only_grp (q₀ - a) _ (by simp [tambaraYamagamiFSymbol]) fun m hm ↦ by
      have hne : a + m ≠ q₀ := fun h ↦ hm (eq_sub_of_add_eq' h)
      have h0 : tambaraYamagamiFSymbol χ τ (.grp a) .duality .duality
          (.grp q₀) .duality (.grp m) = 0 := by simp [tambaraYamagamiFSymbol, hne]
      simp [h0]]
    have hF1 := tambaraYamagamiFSymbol_grp_duality_duality_grp χ τ a q₀
    have hqa : a + (q₀ - a) = q₀ := by abel
    have hF2 : tambaraYamagamiFSymbol χ τ (.grp a) (.grp (q₀ - a)) .duality
        .duality (.grp q₀) .duality = 1 := by
      simpa [hqa] using tambaraYamagamiFSymbol_grp_grp_duality χ τ a (q₀ - a)
    rw [tambaraYamagamiFSymbol_duality_four_grp_grp,
      tambaraYamagamiFSymbol_grp_duality_grp_duality, hF1, hF2,
      tambaraYamagamiFSymbol_duality_four_grp_grp, one_mul, one_mul]
    have hunit : (χ (q₀ - a) r₀)⁻¹ = (χ q₀ r₀)⁻¹ * χ a r₀ := by
      rw [IsSymmetricBicharacter.map_sub_left (χ := χ)]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
    rw [hunit, Units.val_mul]; ring

private lemma pentagon_duality_left {A k : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Field k] {χ : A → A → kˣ} {τ : k} [IsTambaraYamagamiPair χ τ]
    (x₂ x₃ x₄ x₅ p q r t : TambaraYamagamiObj A)
    (hp : tambaraYamagamiFusion .duality x₂ p ≠ 0)
    (hq : tambaraYamagamiFusion p x₃ q ≠ 0) (hx₅ : tambaraYamagamiFusion q x₄ x₅ ≠ 0)
    (hr : tambaraYamagamiFusion x₃ x₄ r ≠ 0) (ht : tambaraYamagamiFusion x₂ r t ≠ 0) :
    tambaraYamagamiFSymbol χ τ p x₃ x₄ x₅ q r * tambaraYamagamiFSymbol χ τ .duality x₂ r x₅ p t =
      ∑ u : TambaraYamagamiObj A, tambaraYamagamiFSymbol χ τ .duality x₂ x₃ q p u *
        tambaraYamagamiFSymbol χ τ .duality u x₄ x₅ q t *
        tambaraYamagamiFSymbol χ τ x₂ x₃ x₄ t u r := by
  cases x₂ <;> cases x₃ <;> cases x₄
  · rename_i b c d
    rw [fusion_duality_grp_ne_zero] at hp; subst hp
    rw [fusion_duality_grp_ne_zero] at hq; subst hq
    rw [fusion_duality_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_grp_grp_ne_zero] at hr; subst hr
    rw [fusion_grp_grp_ne_zero] at ht; subst ht
    rw [sum_ty_only_grp (b + c) _ (by simp [tambaraYamagamiFSymbol]) fun m hm ↦ by
      simp [tambaraYamagamiFSymbol, Ne.symm hm]]
    simp [tambaraYamagamiFSymbol, add_assoc]
  · rename_i b c
    rw [fusion_duality_grp_ne_zero] at hp; subst hp
    rw [fusion_duality_grp_ne_zero] at hq; subst hq
    rcases fusion_duality_duality_ne_zero.mp hx₅ with ⟨e, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hr; subst hr
    rw [fusion_grp_duality_ne_zero] at ht; subst ht
    rw [sum_ty_only_grp (b + c) _ (by simp [tambaraYamagamiFSymbol]) fun m hm ↦ by
      simp [tambaraYamagamiFSymbol, Ne.symm hm]]
    simp [IsSymmetricBicharacter.map_add_left (χ := χ), mul_comm]
  · rename_i b d
    rw [fusion_duality_grp_ne_zero] at hp; subst hp
    rcases fusion_duality_duality_ne_zero.mp hq with ⟨q₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_duality_grp_ne_zero] at hr; subst hr
    rw [fusion_grp_duality_ne_zero] at ht; subst ht
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]]
    have hF1 : tambaraYamagamiFSymbol χ τ .duality .duality (.grp d)
        (.grp (q₀ + d)) (.grp q₀) .duality = 1 := by
      simpa using tambaraYamagamiFSymbol_duality_duality_grp_grp χ τ d (q₀ + d)
    simp [hF1, IsSymmetricBicharacter.map_add_right (χ := χ)]
  · rename_i b
    rw [fusion_duality_grp_ne_zero] at hp; subst hp
    rcases fusion_duality_duality_ne_zero.mp hq with ⟨q₀, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hx₅; subst hx₅
    rcases fusion_duality_duality_ne_zero.mp hr with ⟨r₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at ht; subst ht
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]]
    have hF1 : tambaraYamagamiFSymbol χ τ (.grp b) .duality .duality
        (.grp (b + r₀)) .duality (.grp r₀) = 1 := by
      simpa using tambaraYamagamiFSymbol_grp_duality_duality_grp χ τ b (b + r₀)
    rw [tambaraYamagamiFSymbol_duality_four_grp_grp, tambaraYamagamiFSymbol_duality_grp_grp,
      tambaraYamagamiFSymbol_duality_grp_duality_grp,
      tambaraYamagamiFSymbol_duality_four_grp_grp, hF1, mul_one, mul_one]
    have hunit : (χ q₀ (b + r₀))⁻¹ = (χ b q₀)⁻¹ * (χ q₀ r₀)⁻¹ := by
      rw [IsSymmetricBicharacter.map_add_right (χ := χ), IsSymmetricBicharacter.symm (χ := χ) q₀ b]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
    have hcancel : ((χ b q₀ : kˣ) : k) * (((χ b q₀)⁻¹ : kˣ) : k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hunit, Units.val_mul]
    linear_combination -τ * (((χ q₀ r₀)⁻¹ : kˣ) : k) * hcancel
  · rename_i c d
    rcases fusion_duality_duality_ne_zero.mp hp with ⟨p₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at hq hr; subst hq hr
    rw [fusion_grp_grp_ne_zero] at hx₅; subst hx₅
    rw [fusion_duality_grp_ne_zero] at ht; subst ht
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]]
    have hassoc : p₀ + (c + d) = p₀ + c + d := by abel
    simp [tambaraYamagamiFSymbol, hassoc]
  · rename_i c
    rcases fusion_duality_duality_ne_zero.mp hp with ⟨p₀, rfl⟩
    rw [fusion_grp_grp_ne_zero] at hq; subst hq
    rw [fusion_grp_duality_ne_zero] at hx₅ hr; subst hx₅ hr
    rcases fusion_duality_duality_ne_zero.mp ht with ⟨t₀, rfl⟩
    rw [sum_ty_only_duality _ fun m ↦ by simp [tambaraYamagamiFSymbol]]
    have hF1 : tambaraYamagamiFSymbol χ τ .duality .duality (.grp c)
        (.grp (p₀ + c)) (.grp p₀) .duality = 1 := by
      simpa using tambaraYamagamiFSymbol_duality_duality_grp_grp χ τ c (p₀ + c)
    rw [tambaraYamagamiFSymbol_grp_grp_duality, tambaraYamagamiFSymbol_duality_four_grp_grp,
      hF1, tambaraYamagamiFSymbol_duality_four_grp_grp,
      tambaraYamagamiFSymbol_duality_grp_duality_grp, one_mul, one_mul]
    have hunit : (χ (p₀ + c) t₀)⁻¹ * χ c t₀ = (χ p₀ t₀)⁻¹ := by
      rw [IsSymmetricBicharacter.map_add_left (χ := χ)]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
    rw [mul_assoc, ← Units.val_mul, hunit]
  · rename_i d
    rcases fusion_duality_duality_ne_zero.mp hp with ⟨p₀, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hq; subst hq
    rw [fusion_duality_grp_ne_zero] at hr; subst hr
    rw [fusion_duality_grp_ne_zero] at hx₅; subst hx₅
    rcases fusion_duality_duality_ne_zero.mp ht with ⟨t₀, rfl⟩
    rw [sum_ty_only_grp (t₀ - d) _ (by simp [tambaraYamagamiFSymbol]) fun m hm ↦ by
      have hne : m + d ≠ t₀ := fun h ↦ hm (eq_sub_of_add_eq h)
      have h0 : tambaraYamagamiFSymbol χ τ .duality (.grp m) (.grp d)
          .duality .duality (.grp t₀) = 0 := by simp [tambaraYamagamiFSymbol, hne]
      simp [h0]]
    have hF1 : tambaraYamagamiFSymbol χ τ .duality (.grp (t₀ - d)) (.grp d)
        .duality .duality (.grp t₀) = 1 := by
      simpa [sub_add_cancel] using tambaraYamagamiFSymbol_duality_grp_grp χ τ (t₀ - d) d
    have hF2 := tambaraYamagamiFSymbol_duality_duality_grp_grp χ τ d t₀
    rw [tambaraYamagamiFSymbol_grp_duality_grp_duality,
      tambaraYamagamiFSymbol_duality_four_grp_grp,
      tambaraYamagamiFSymbol_duality_four_grp_grp, hF1, hF2, mul_one, mul_one]
    have hunit : (χ p₀ (t₀ - d))⁻¹ = χ p₀ d * (χ p₀ t₀)⁻¹ := by
      rw [IsSymmetricBicharacter.map_sub_right (χ := χ)]
      exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
    rw [hunit, Units.val_mul]; ring
  · rcases fusion_duality_duality_ne_zero.mp hp with ⟨e, rfl⟩
    rw [fusion_grp_duality_ne_zero] at hq; subst hq
    rcases fusion_duality_duality_ne_zero.mp hx₅ with ⟨c, rfl⟩
    rcases fusion_duality_duality_ne_zero.mp hr with ⟨r₀, rfl⟩
    rw [fusion_duality_grp_ne_zero] at ht; subst ht
    rw [sum_tambaraYamagamiObj]
    simp only [tambaraYamagamiFSymbol_duality_four_grp_duality, zero_mul, add_zero,
      tambaraYamagamiFSymbol_duality_four_grp_grp, tambaraYamagamiFSymbol_duality_grp_duality_grp]
    have hL : tambaraYamagamiFSymbol χ τ (.grp e) .duality .duality (.grp c) .duality (.grp r₀) *
        tambaraYamagamiFSymbol χ τ .duality .duality (.grp r₀) (.grp c) (.grp e) .duality =
        if e + r₀ = c then 1 else 0 := by
      by_cases her : e + r₀ = c <;> simp [tambaraYamagamiFSymbol, her]
    have hR : ∑ m : A, (τ * (((χ e m)⁻¹ : kˣ) : k)) * ((χ m c : kˣ) : k) *
          (τ * (((χ m r₀)⁻¹ : kˣ) : k)) =
        τ ^ 2 * ∑ m : A, ((χ m (c - e - r₀) : kˣ) : k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hch : χ m (c - e - r₀) = (χ e m)⁻¹ * χ m c * (χ m r₀)⁻¹ := by
        rw [IsSymmetricBicharacter.map_sub_right (χ := χ),
          IsSymmetricBicharacter.map_sub_right (χ := χ),
          IsSymmetricBicharacter.symm (χ := χ) e m]
        exact Additive.ofMul.injective (by simp only [ofMul_mul, ofMul_inv]; abel)
      rw [hch, Units.val_mul, Units.val_mul]; ring
    rw [hL, hR, sum_bicharacter_left_eq_ite]
    by_cases her : e + r₀ = c
    · have h0 : c - e - r₀ = 0 := by rw [← her]; abel
      simp [her, h0, mul_comm, IsTambaraYamagamiPair.card_mul_sq (χ := χ) (τ := τ)]
    · have h0 : c - e - r₀ ≠ 0 := fun h ↦ her (by
        have h1 : c - e = r₀ := sub_eq_zero.mp h
        have h2 : c = r₀ + e := eq_add_of_sub_eq h1
        rw [h2, add_comm])
      simp [her, h0]

/-- **Tambara–Yamagami Pentagon Coherence Theorem**: for a unit-normalized pairing
`χ : A → A → kˣ` (`χ 0 a = 1` and `χ a 0 = 1`) and scalar `τ : k` over a finite additive
commutative group `A` and field `k`, `tambaraYamagamiFSymbol χ τ` satisfies the Moore–Seiberg
pentagon equation if and only if `(χ, τ)` is a Tambara–Yamagami pair. -/
theorem tambaraYamagami_pentagon_iff {A k : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Field k] (χ : A → A → kˣ) (τ : k) (hnorm : ∀ a : A, χ 0 a = 1 ∧ χ a 0 = 1) :
    SatisfiesPentagon tambaraYamagamiFusion (tambaraYamagamiFSymbol χ τ) ↔
      IsTambaraYamagamiPair χ τ :=
  ⟨isTambaraYamagamiPair_of_pentagon hnorm, fun hpair ↦ by
    intro x₁ x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht htx₅
    cases x₁ with
    | grp a => exact pentagon_grp_left τ a x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht htx₅
    | duality => exact pentagon_duality_left x₂ x₃ x₄ x₅ p q r t hp hq hx₅ hr ht⟩

end PentagonAndGauge

/-! ### 5. Cyclic `ZMod N` specialization over `ℂ` and sharpness witnesses -/

section ZModSpecialization

/-- Canonical symmetric non-degenerate bicharacter on `ZMod N` (non-degenerate when `[NeZero N]`)
valued in `ℂˣ`, sending `(a, b)` to `exp(2πi * a.val * b.val / N)`. -/
noncomputable def zmodTambaraYamagamiBicharacter (N : ℕ) (a b : ZMod N) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (N : ℂ)))
    (Complex.exp_ne_zero _)

theorem zmodTambaraYamagamiBicharacter_def (N : ℕ) (a b : ZMod N) :
    zmodTambaraYamagamiBicharacter N a b =
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (N : ℂ)))
        (Complex.exp_ne_zero _) := rfl

@[simp, grind =] theorem coe_zmodTambaraYamagamiBicharacter (N : ℕ) (a b : ZMod N) :
    ((zmodTambaraYamagamiBicharacter N a b : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (N : ℂ)) := rfl

/-- `zmodTambaraYamagamiBicharacter N a b` agrees with `ZMod.stdAddChar (a * b)`. -/
theorem coe_zmodTambaraYamagamiBicharacter_eq_stdAddChar (N : ℕ) [NeZero N] (a b : ZMod N) :
    ((zmodTambaraYamagamiBicharacter N a b : ℂˣ) : ℂ) = ZMod.stdAddChar (a * b) := by
  have hab : (((a.val * b.val : ℕ) : ZMod N)) = a * b := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hab, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, coe_zmodTambaraYamagamiBicharacter]

/-- `zmodTambaraYamagamiBicharacter N` is a symmetric non-degenerate bicharacter for every
`N ≠ 0`. -/
instance instIsNondegenerateBicharacterZMod (N : ℕ) [NeZero N] :
    IsNondegenerateBicharacter (zmodTambaraYamagamiBicharacter N) where
  map_add_left a₁ a₂ b := Units.ext <| by
    simp only [Units.val_mul, coe_zmodTambaraYamagamiBicharacter_eq_stdAddChar, add_mul,
      AddChar.map_add_eq_mul]
  map_add_right a b₁ b₂ := Units.ext <| by
    simp only [Units.val_mul, coe_zmodTambaraYamagamiBicharacter_eq_stdAddChar, mul_add,
      AddChar.map_add_eq_mul]
  symm a b := Units.ext <| by
    simp only [coe_zmodTambaraYamagamiBicharacter_eq_stdAddChar, mul_comm]
  eq_zero_of_forall_eq_one a ha := by
    have h1 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (ha 1)
    rw [coe_zmodTambaraYamagamiBicharacter_eq_stdAddChar, mul_one, Units.val_one,
      ← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at h1
    exact ZMod.injective_stdAddChar h1

/-- Sign-indexed duality scalar `τ = ε / √N ∈ ℂ` (`ε ∈ {1, -1}`) for `ZMod N`. -/
noncomputable def zmodTambaraYamagamiTau (N : ℕ) (ε : ℤˣ) : ℂ :=
  ((ε : ℤ) : ℂ) / (Real.sqrt N : ℂ)

theorem zmodTambaraYamagamiTau_def (N : ℕ) (ε : ℤˣ) :
    zmodTambaraYamagamiTau N ε = ((ε : ℤ) : ℂ) / (Real.sqrt N : ℂ) := rfl

@[simp, grind =] theorem zmodTambaraYamagamiTau_apply (N : ℕ) (ε : ℤˣ) :
    zmodTambaraYamagamiTau N ε = ((ε : ℤ) : ℂ) / (Real.sqrt N : ℂ) := rfl

/-- `(zmodTambaraYamagamiBicharacter N, zmodTambaraYamagamiTau N ε)` is a valid Tambara–Yamagami
pair for every `N ≠ 0` and sign `ε : ℤˣ`. -/
instance instIsTambaraYamagamiPairZMod (N : ℕ) [NeZero N] (ε : ℤˣ) :
    IsTambaraYamagamiPair (zmodTambaraYamagamiBicharacter N) (zmodTambaraYamagamiTau N ε) where
  card_mul_sq := by
    have hsqR : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
      norm_cast; exact Real.sq_sqrt (Nat.cast_nonneg N)
    have hε : ((ε : ℤ) : ℂ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    rw [ZMod.card, zmodTambaraYamagamiTau_apply, div_pow, hε, hsqR,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))]

/-- Coherence of the cyclic `ZMod N` Tambara–Yamagami `F`-symbols over `ℂ` for both signs
`ε : ℤˣ`. -/
theorem satisfiesPentagon_zmodTambaraYamagami (N : ℕ) [NeZero N] (ε : ℤˣ) :
    SatisfiesPentagon tambaraYamagamiFusion
      (tambaraYamagamiFSymbol (zmodTambaraYamagamiBicharacter N)
        (zmodTambaraYamagamiTau N ε)) :=
  (tambaraYamagami_pentagon_iff _ _ fun a ↦
    ⟨IsSymmetricBicharacter.map_zero_left a, IsSymmetricBicharacter.map_zero_right a⟩).mpr
      inferInstance

/-- Non-vacuity and non-tautology witnesses for `IsNondegenerateBicharacter` on the nontrivial
carrier `ZMod 2`. -/
theorem exists_isNondegenerate_and_not_isNondegenerate_zmod2 :
    (∃ χ : ZMod 2 → ZMod 2 → ℂˣ, IsNondegenerateBicharacter χ) ∧
      (∃ χ : ZMod 2 → ZMod 2 → ℂˣ, IsSymmetricBicharacter χ ∧ ¬ IsNondegenerateBicharacter χ) := by
  refine ⟨⟨zmodTambaraYamagamiBicharacter 2, inferInstance⟩, ⟨fun _ _ ↦ 1, ?_, ?_⟩⟩
  · exact ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  · intro hnd
    have h10 : (1 : ZMod 2) = 0 := hnd.eq_zero_of_forall_eq_one 1 fun _ ↦ rfl
    exact one_ne_zero h10

/-- Positive Ising-type pentagon coherence witnesses on `ZMod 2` for both `ε = 1` and `ε = -1`,
with distinct duality scalars. -/
theorem satisfiesPentagon_zmod2_both_signs :
    SatisfiesPentagon tambaraYamagamiFusion
        (tambaraYamagamiFSymbol (zmodTambaraYamagamiBicharacter 2)
          (zmodTambaraYamagamiTau 2 1)) ∧
      SatisfiesPentagon tambaraYamagamiFusion
        (tambaraYamagamiFSymbol (zmodTambaraYamagamiBicharacter 2)
          (zmodTambaraYamagamiTau 2 (-1))) ∧
      zmodTambaraYamagamiTau 2 1 ≠ zmodTambaraYamagamiTau 2 (-1) := by
  refine ⟨satisfiesPentagon_zmodTambaraYamagami 2 1,
    satisfiesPentagon_zmodTambaraYamagami 2 (-1), ?_⟩
  intro heq
  have hsqrt : (Real.sqrt (2 : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hmul := congrArg (· * (Real.sqrt (2 : ℕ) : ℂ)) heq
  dsimp only [zmodTambaraYamagamiTau_apply] at hmul
  rw [div_mul_cancel₀ _ hsqrt, div_mul_cancel₀ _ hsqrt] at hmul
  norm_num at hmul

/-- Positive pentagon coherence witnesses on `ZMod 3` for both `ε = 1` and `ε = -1`. -/
theorem satisfiesPentagon_zmod3_both_signs :
    SatisfiesPentagon tambaraYamagamiFusion
        (tambaraYamagamiFSymbol (zmodTambaraYamagamiBicharacter 3)
          (zmodTambaraYamagamiTau 3 1)) ∧
      SatisfiesPentagon tambaraYamagamiFusion
        (tambaraYamagamiFSymbol (zmodTambaraYamagamiBicharacter 3)
          (zmodTambaraYamagamiTau 3 (-1))) :=
  ⟨satisfiesPentagon_zmodTambaraYamagami 3 1, satisfiesPentagon_zmodTambaraYamagami 3 (-1)⟩

/-- **Sharpness witness 1**: omitting the `1 / √N` normalization (`τ = 1`) for `2 ≤ N` violates the
Moore–Seiberg pentagon equation. -/
theorem not_satisfiesPentagon_zmod_tau_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ¬ SatisfiesPentagon tambaraYamagamiFusion
      (tambaraYamagamiFSymbol (zmodTambaraYamagamiBicharacter N) (1 : ℂ)) := by
  intro hp
  have hpair := (tambaraYamagami_pentagon_iff (zmodTambaraYamagamiBicharacter N) 1 fun a ↦
    ⟨IsSymmetricBicharacter.map_zero_left a, IsSymmetricBicharacter.map_zero_right a⟩).mp hp
  have hc := hpair.card_mul_sq
  rw [ZMod.card, one_pow, mul_one] at hc
  have hN1 : N = 1 := by simpa using hc
  omega

/-- Modified `F`-symbol replacing `(χ e m)⁻¹` by the uninverted phase `χ e m` in the four-duality
sector `[F^{duality, duality, duality}_{duality}]_{grp e, grp m}`. -/
def tambaraYamagamiFlippedFSymbol {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]
    (χ : A → A → kˣ) (τ : k) (x₁ x₂ x₃ x₄ p q : TambaraYamagamiObj A) : k :=
  if tambaraYamagamiFusion x₁ x₂ p ≠ 0 ∧ tambaraYamagamiFusion p x₃ x₄ ≠ 0 ∧
      tambaraYamagamiFusion x₂ x₃ q ≠ 0 ∧ tambaraYamagamiFusion x₁ q x₄ ≠ 0 then
    match x₁, x₂, x₃, x₄, p, q with
    | .grp a, .duality, .grp b, .duality, .duality, .duality => ((χ a b : kˣ) : k)
    | .duality, .grp a, .duality, .grp b, .duality, .duality => ((χ a b : kˣ) : k)
    | .duality, .duality, .duality, .duality, .grp e, .grp m => τ * ((χ e m : kˣ) : k)
    | _, _, _, _, _, _ => 1
  else 0

theorem tambaraYamagamiFlippedFSymbol_def {A k : Type*} [AddCommGroup A] [DecidableEq A]
    [CommRing k] (χ : A → A → kˣ) (τ : k) (x₁ x₂ x₃ x₄ p q : TambaraYamagamiObj A) :
    tambaraYamagamiFlippedFSymbol χ τ x₁ x₂ x₃ x₄ p q =
      if tambaraYamagamiFusion x₁ x₂ p ≠ 0 ∧ tambaraYamagamiFusion p x₃ x₄ ≠ 0 ∧
          tambaraYamagamiFusion x₂ x₃ q ≠ 0 ∧ tambaraYamagamiFusion x₁ q x₄ ≠ 0 then
        match x₁, x₂, x₃, x₄, p, q with
        | .grp a, .duality, .grp b, .duality, .duality, .duality => ((χ a b : kˣ) : k)
        | .duality, .grp a, .duality, .grp b, .duality, .duality => ((χ a b : kˣ) : k)
        | .duality, .duality, .duality, .duality, .grp e, .grp m => τ * ((χ e m : kˣ) : k)
        | _, _, _, _, _, _ => 1
      else 0 := rfl

@[simp, grind =] theorem tambaraYamagamiFlippedFSymbol_duality_four_grp_grp
    {A k : Type*} [AddCommGroup A] [DecidableEq A] [CommRing k]
    (χ : A → A → kˣ) (τ : k) (e m : A) :
    tambaraYamagamiFlippedFSymbol χ τ .duality .duality .duality .duality (.grp e) (.grp m) =
      τ * ((χ e m : kˣ) : k) := by simp [tambaraYamagamiFlippedFSymbol]

/-- **Sharpness witness 2**: replacing `(χ e m)⁻¹` by `χ e m` in `F^{duality, duality, duality}`
violates the Moore–Seiberg pentagon equation on `ZMod 3` for every scalar `τ : ℂ` (in particular
for `τ = ± 1 / √3`). -/
theorem not_satisfiesPentagon_zmod3_flipped_phase (τ : ℂ) :
    ¬ SatisfiesPentagon tambaraYamagamiFusion
      (tambaraYamagamiFlippedFSymbol (zmodTambaraYamagamiBicharacter 3) τ) := by
  intro hp
  by_cases hτ : τ = 0
  · subst hτ
    have h0 := hp .duality .duality .duality .duality (.grp 0) (.grp 0) .duality (.grp 0) .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_tambaraYamagamiObj] at h0
    simp [tambaraYamagamiFlippedFSymbol] at h0
  · have h1 := hp (.grp 1) .duality .duality .duality .duality .duality (.grp 1) (.grp 1) .duality
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [sum_ty_only_grp 0 _ (by simp [tambaraYamagamiFlippedFSymbol]) fun m hm ↦ by
      have hne : (1 : ZMod 3) + m ≠ 1 := by simpa using hm
      have h0 : tambaraYamagamiFlippedFSymbol (zmodTambaraYamagamiBicharacter 3) τ
          (.grp 1) .duality .duality (.grp 1) .duality (.grp m) = 0 := by
        simp [tambaraYamagamiFlippedFSymbol, hne]
      simp [h0]] at h1
    have hL : tambaraYamagamiFlippedFSymbol (zmodTambaraYamagamiBicharacter 3) τ
          .duality .duality .duality .duality (.grp 1) (.grp 1) *
        tambaraYamagamiFlippedFSymbol (zmodTambaraYamagamiBicharacter 3) τ
          (.grp 1) .duality (.grp 1) .duality .duality .duality =
        τ * (ZMod.stdAddChar (1 : ZMod 3) * ZMod.stdAddChar (1 : ZMod 3)) := by
      simp only [tambaraYamagamiFlippedFSymbol, tambaraYamagamiFusion_duality_duality_grp,
        tambaraYamagamiFusion_grp_duality_duality, tambaraYamagamiFusion_duality_grp_duality,
        ne_eq, one_ne_zero, not_false_eq_true, and_self, ↓reduceIte,
        coe_zmodTambaraYamagamiBicharacter_eq_stdAddChar, mul_one, mul_assoc]
    have hR : tambaraYamagamiFlippedFSymbol (zmodTambaraYamagamiBicharacter 3) τ
          (.grp 1) .duality .duality (.grp 1) .duality (.grp 0) *
        tambaraYamagamiFlippedFSymbol (zmodTambaraYamagamiBicharacter 3) τ
          (.grp 1) (.grp 0) .duality .duality (.grp 1) .duality *
        tambaraYamagamiFlippedFSymbol (zmodTambaraYamagamiBicharacter 3) τ
          .duality .duality .duality .duality (.grp 0) (.grp 1) = τ := by
      simp [tambaraYamagamiFlippedFSymbol,
        IsSymmetricBicharacter.map_zero_left (χ := zmodTambaraYamagamiBicharacter 3)]
    rw [hL, hR, ← AddChar.map_add_eq_mul] at h1
    have hchar : ZMod.stdAddChar ((1 : ZMod 3) + 1) = ZMod.stdAddChar (0 : ZMod 3) := by
      rw [(ZMod.stdAddChar (N := 3)).map_zero_eq_one]
      exact mul_left_cancel₀ hτ (by simpa using h1)
    have h20 : ((1 : ZMod 3) + 1) = 0 := ZMod.injective_stdAddChar hchar
    exact (by decide : ((1 : ZMod 3) + 1) ≠ 0) h20

end ZModSpecialization

end CategoryTheory
