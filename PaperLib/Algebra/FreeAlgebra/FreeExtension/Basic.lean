module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic

/-!
# Free Associative Semiring and Ring Extensions

Given an arbitrary (not necessarily commutative) unital associative semiring or ring `R` and a type
`X` of indeterminates, this module constructs the **free associative semiring/ring extension**
`FreeExtension R X` ($R\langle X \rangle_{\mathrm{ext}} \cong R *_{\mathbb{N}}
\mathbb{N}\langle X \rangle$; Lausch–Nöbauer, *Algebra of Polynomials*, Ch. 1, §2; Cohn, *Free
Rings and Their Relations*, Ch. 0) as `RingQuot (FreeExtension.Rel R X)` over
`FreeAlgebra ℕ (R ⊕ X)`. Scalars `C r` and indeterminates `X x` need not commute.

## Main declarations

- `PaperLib.FreeExtension.Rel`, `PaperLib.FreeExtension`, `PaperLib.FreeExtension.C`,
  `PaperLib.FreeExtension.X`: defining scalar relation, quotient carrier, scalar homomorphism,
  indeterminate map, and compatible `Semiring` and `Ring` structures (`commute_C_natCast`,
  `C_neg_one_mul`, `mul_C_neg_one`, `commute_C_intCast`).
- `PaperLib.FreeExtension.hom_ext`, `PaperLib.FreeExtension.lift`,
  `PaperLib.FreeExtension.coprodLiftEquiv` (with alias `PaperLib.FreeExtension.liftEquiv`),
  `PaperLib.FreeExtension.induction_on`, `PaperLib.FreeExtension.adjoin_C_X_eq_top`,
  `PaperLib.FreeExtension.subringClosure_C_X_eq_top`: universal coproduct property, structural
  induction, and generation.
- `PaperLib.FreeExtension.eval`, `PaperLib.FreeExtension.subst`,
  `PaperLib.FreeExtension.C_injective`, `PaperLib.FreeExtension.nontrivial_iff`,
  `PaperLib.FreeExtension.X_injective`, `PaperLib.FreeExtension.X_ne_C`: evaluation, polynomial
  substitution, faithfulness of `C` and `X`, and scalar-indeterminate disjointness.
- `PaperLib.FreeExtension.map`, `PaperLib.FreeExtension.congr`,
  `PaperLib.FreeExtension.mulOppositeEquiv`, `PaperLib.FreeExtension.isEmptyEquiv`,
  `PaperLib.FreeExtension.sumEquiv`: bifunctoriality, congruence, opposite isomorphism,
  empty-alphabet collapse, and iterated extension isomorphism.
- `PaperLib.FreeExtension.exists_finset_lift_eq_of_eqOn`,
  `PaperLib.FreeExtension.exists_finset_eval_eq_of_eqOn`,
  `PaperLib.FreeExtension.exists_finset_subst_eq_of_eqOn`: universal finite variable support.
- `PaperLib.FreeExtension.toFreeAlgebra`, `PaperLib.FreeExtension.toFreeAlgebra_surjective`,
  `PaperLib.FreeExtension.equivFreeAlgebraOfCommute`,
  `PaperLib.FreeExtension.equivFreeAlgebraOfSurjectiveNatCast`,
  `PaperLib.FreeExtension.equivFreeAlgebraOfSurjectiveIntCast`,
  `PaperLib.FreeExtension.natEquivFreeAlgebra`, `PaperLib.FreeExtension.intEquivFreeAlgebra`,
  `PaperLib.FreeExtension.zmodEquivFreeAlgebra`: comparison with `FreeAlgebra R X` and
  prime-quotient isomorphisms.
- `PaperLib.FreeExtension.C_single_mul_X_ne_X_mul_C_single`,
  `PaperLib.FreeExtension.X_false_mul_X_true_ne`,
  `PaperLib.FreeExtension.C_piSingle_mul_X_ne_X_mul_C_piSingle`,
  `PaperLib.FreeExtension.not_injective_toFreeAlgebra`: explicit noncommutative separation
  witnesses.
-/

public section

namespace PaperLib

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

namespace FreeExtension

/-- Defining scalar relation on `FreeAlgebra ℕ (R ⊕ X)` imposing that
`r ↦ FreeAlgebra.ι ℕ (Sum.inl r)` preserves `0`, `1`, addition, and multiplication. -/
inductive Rel (R : Type u) (X : Type v) [Semiring R] :
    FreeAlgebra ℕ (R ⊕ X) → FreeAlgebra ℕ (R ⊕ X) → Prop
  | /-- Preservation of `0`. -/
    zero : Rel R X (FreeAlgebra.ι ℕ (Sum.inl 0)) 0
  | /-- Preservation of `1`. -/
    one : Rel R X (FreeAlgebra.ι ℕ (Sum.inl 1)) 1
  | /-- Preservation of addition. -/
    add (r s : R) :
    Rel R X (FreeAlgebra.ι ℕ (Sum.inl (r + s)))
      (FreeAlgebra.ι ℕ (Sum.inl r) + FreeAlgebra.ι ℕ (Sum.inl s))
  | /-- Preservation of multiplication. -/
    mul (r s : R) :
    Rel R X (FreeAlgebra.ι ℕ (Sum.inl (r * s)))
      (FreeAlgebra.ι ℕ (Sum.inl r) * FreeAlgebra.ι ℕ (Sum.inl s))

end FreeExtension

/-- The free associative semiring (or ring) extension $R\langle X \rangle_{\mathrm{ext}}$ of an
arbitrary unital associative semiring `R` by a family `X` of noncommuting indeterminates, realized
as `RingQuot (FreeExtension.Rel R X)` (the categorical coproduct
$R *_{\mathbb{N}} \mathbb{N}\langle X \rangle$). -/
@[expose]
def FreeExtension (R : Type u) (X : Type v) [Semiring R] : Type (max u v) :=
  RingQuot (FreeExtension.Rel R X)

namespace FreeExtension

/-! ### Presentation, Generators, and Induced Ring Structure -/

section Semiring

variable {R : Type u} {ι : Type v} [Semiring R]

/-- Unital associative semiring structure on `FreeExtension R ι`. -/
instance instSemiring : Semiring (FreeExtension R ι) :=
  inferInstanceAs (Semiring (RingQuot (Rel R ι)))

/-- `FreeExtension R ι` is inhabited by `0`. -/
instance instInhabited : Inhabited (FreeExtension R ι) :=
  ⟨0⟩

/-- The canonical unital semiring homomorphism embedding scalars `R` into `FreeExtension R ι`. -/
def C : R →+* FreeExtension R ι where
  toFun r := RingQuot.mkRingHom (Rel R ι) (FreeAlgebra.ι ℕ (Sum.inl r))
  map_one' := (RingQuot.mkRingHom_rel Rel.one).trans (map_one _)
  map_mul' r s := (RingQuot.mkRingHom_rel (Rel.mul r s)).trans (map_mul _ _ _)
  map_zero' := (RingQuot.mkRingHom_rel Rel.zero).trans (map_zero _)
  map_add' r s := (RingQuot.mkRingHom_rel (Rel.add r s)).trans (map_add _ _ _)

/-- The canonical inclusion of indeterminates `ι` into `FreeExtension R ι`. -/
def X (x : ι) : FreeExtension R ι :=
  RingQuot.mkRingHom (Rel R ι) (FreeAlgebra.ι ℕ (Sum.inr x))

private def mkHom : FreeAlgebra ℕ (R ⊕ ι) →+* FreeExtension R ι :=
  RingQuot.mkRingHom (Rel R ι)

private theorem C_eq_mkHom (r : R) :
    (C r : FreeExtension R ι) = mkHom (FreeAlgebra.ι ℕ (Sum.inl r)) :=
  rfl

private theorem X_eq_mkHom (x : ι) :
    (X x : FreeExtension R ι) = mkHom (FreeAlgebra.ι ℕ (Sum.inr x)) :=
  rfl

private theorem mkHom_algebraMap_nat (n : ℕ) :
    mkHom (algebraMap ℕ (FreeAlgebra ℕ (R ⊕ ι)) n) = C (n : R) := by
  simp

/-- Natural-number scalar images `C (n : R)` commute with every element of `FreeExtension R ι`. -/
theorem commute_C_natCast (n : ℕ) (p : FreeExtension R ι) :
    Commute (C (n : R)) p := by
  rw [map_natCast]
  exact Nat.cast_commute n p

end Semiring

section Ring

variable {R : Type u} {ι : Type v} [Ring R]

/-- Unital associative ring structure on `FreeExtension R ι` when `R` is a ring, defined via
`-p = C (-1) * p` so that the underlying `Semiring` agrees definitionally with `instSemiring`. -/
instance instRing : Ring (FreeExtension R ι) where
  __ := (inferInstance : Semiring (FreeExtension R ι))
  neg p := C (-1 : R) * p
  sub p q := p + C (-1 : R) * q
  sub_eq_add_neg _ _ := rfl
  zsmul z p := C (z : R) * p
  zsmul_zero' p := by change C ((0 : ℤ) : R) * p = 0; simp
  zsmul_succ' n p := by
    change C ((Int.ofNat n.succ : ℤ) : R) * p = C ((Int.ofNat n : ℤ) : R) * p + p
    simp [Nat.cast_succ, add_mul]
  zsmul_neg' n p := by
    change C (Int.negSucc n : R) * p = C (-1 : R) * (C ((n.succ : ℤ) : R) * p)
    rw [← mul_assoc, ← map_mul]
    simp [Int.negSucc_eq]
  neg_add_cancel p := by
    nth_rw 2 [← one_mul p]
    rw [← add_mul, ← map_one C, ← map_add, neg_add_cancel, map_zero, zero_mul]
  intCast z := C (z : R)
  intCast_ofNat n := by change C ((n : ℤ) : R) = (n : FreeExtension R ι); simp
  intCast_negSucc n := by
    change C (Int.negSucc n : R) = C (-1 : R) * ((n + 1 : ℕ) : FreeExtension R ι)
    rw [← map_natCast C, ← map_mul]
    simp [Int.negSucc_eq]

-- Verify definitional compatibility between `Ring.toSemiring` and `instSemiring`.
example {A : Type u} {B : Type v} [Ring A] :
    (@Ring.toSemiring (FreeExtension A B) inferInstance) =
      (inferInstance : Semiring (FreeExtension A B)) :=
  rfl

/-- The image of `-1 : R` under `C` is `-1` in `FreeExtension R ι`. -/
theorem C_neg_one : (C (-1 : R) : FreeExtension R ι) = -1 := by rw [map_neg, map_one]

/-- Left multiplication by `C (-1)` in `FreeExtension R ι` equals negation. -/
theorem C_neg_one_mul (p : FreeExtension R ι) : C (-1 : R) * p = -p := by
  rw [C_neg_one, neg_one_mul]

/-- Right multiplication by `C (-1)` in `FreeExtension R ι` equals negation. -/
theorem mul_C_neg_one (p : FreeExtension R ι) : p * C (-1 : R) = -p := by
  rw [C_neg_one, mul_neg_one]

/-- Integer scalar images `C (z : R)` commute with every element of `FreeExtension R ι`. -/
theorem commute_C_intCast (z : ℤ) (p : FreeExtension R ι) : Commute (C (z : R)) p := by
  rw [map_intCast]; exact Int.cast_commute z p

end Ring

/-! ### Universal Coproduct Property and Structural Induction -/

section Universal

variable {R : Type u} {ι : Type v} {S : Type w} {T : Type u₁}
variable [Semiring R] [Semiring S] [Semiring T]

/-- Two semiring homomorphisms out of `FreeExtension R ι` are equal if they agree on `C` and on
every indeterminate `X x`. -/
@[ext 1100]
theorem hom_ext {f g : FreeExtension R ι →+* S} (hC : f.comp C = g.comp C)
    (hX : ∀ x : ι, f (X x) = g (X x)) : f = g := by
  refine RingQuot.ringQuot_ext (r := Rel R ι) f g (RingHom.ext fun a ↦ ?_)
  change f (mkHom a) = g (mkHom a)
  induction a with
  | grade0 n => rw [mkHom_algebraMap_nat]; exact DFunLike.congr_fun hC (n : R)
  | grade1 z =>
    rcases z with r | x
    · rw [← C_eq_mkHom]; exact DFunLike.congr_fun hC r
    · rw [← X_eq_mkHom]; exact hX x
  | mul _ _ ha hb => simp [ha, hb]
  | add _ _ ha hb => simp [ha, hb]

/-- Pointwise variant of `FreeExtension.hom_ext`. -/
theorem hom_ext' {f g : FreeExtension R ι →+* S} (hC : ∀ r : R, f (C r) = g (C r))
    (hX : ∀ x : ι, f (X x) = g (X x)) : f = g :=
  hom_ext (RingHom.ext hC) hX

private theorem liftPre_respects_rel (φ : R →+* S) (v : ι → S) :
    ∀ ⦃a b : FreeAlgebra ℕ (R ⊕ ι)⦄, Rel R ι a b →
      (FreeAlgebra.lift ℕ (Sum.elim φ v)).toRingHom a =
        (FreeAlgebra.lift ℕ (Sum.elim φ v)).toRingHom b := by
  rintro _ _ (_ | _ | ⟨r, s⟩ | ⟨r, s⟩) <;> simp

/-- Universal coproduct lift: given a unital semiring homomorphism `φ : R →+* S` and a map
`v : ι → S` into any unital associative semiring `S`, `lift φ v` is the unique semiring
homomorphism `FreeExtension R ι →+* S` extending `φ` along `C` and `v` along `X`. -/
def lift (φ : R →+* S) (v : ι → S) : FreeExtension R ι →+* S :=
  RingQuot.lift ⟨(FreeAlgebra.lift ℕ (Sum.elim φ v)).toRingHom, liftPre_respects_rel φ v⟩

@[simp, grind =]
theorem lift_C (φ : R →+* S) (v : ι → S) (r : R) : lift φ v (C r) = φ r :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (FreeAlgebra.lift_ι_apply _ (Sum.inl r))

@[simp]
theorem lift_comp_C (φ : R →+* S) (v : ι → S) : (lift φ v).comp C = φ :=
  RingHom.ext (lift_C φ v)

@[simp, grind =]
theorem lift_X (φ : R →+* S) (v : ι → S) (x : ι) : lift φ v (X x) = v x :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (FreeAlgebra.lift_ι_apply _ (Sum.inr x))

/-- Uniqueness characterization of `FreeExtension.lift`. -/
theorem lift_unique {φ : R →+* S} {v : ι → S} {f : FreeExtension R ι →+* S} :
    f = lift φ v ↔ f.comp C = φ ∧ ∀ x : ι, f (X x) = v x :=
  ⟨by rintro rfl; exact ⟨lift_comp_C φ v, lift_X φ v⟩,
   fun ⟨hC, hX⟩ ↦ hom_ext (hC.trans (lift_comp_C φ v).symm) fun x ↦
     (hX x).trans (lift_X φ v x).symm⟩

@[simp]
theorem lift_comp_C_X (f : FreeExtension R ι →+* S) :
    lift (f.comp C) (fun x ↦ f (X x)) = f := by ext a <;> simp

@[simp]
theorem lift_C_X : lift (C : R →+* FreeExtension R ι) X = RingHom.id _ :=
  lift_comp_C_X (RingHom.id _)

/-- Post-composing `FreeExtension.lift` with a semiring homomorphism `h : S →+* T`. -/
@[simp]
theorem comp_lift (h : S →+* T) (φ : R →+* S) (v : ι → S) :
    h.comp (lift φ v) = lift (h.comp φ) (h ∘ v) := by ext a <;> simp

/-- Bundled universal coproduct equivalence between pairs `(φ : R →+* S, v : ι → S)` and unital
semiring homomorphisms `FreeExtension R ι →+* S`. -/
def coprodLiftEquiv : ((R →+* S) × (ι → S)) ≃ (FreeExtension R ι →+* S) where
  toFun p := lift p.1 p.2
  invFun f := (f.comp C, fun x ↦ f (X x))
  left_inv p := by rcases p with ⟨φ, v⟩; ext a <;> simp
  right_inv := lift_comp_C_X

/-- Forward evaluation of `FreeExtension.coprodLiftEquiv` as `FreeExtension.lift`. -/
@[simp, grind =]
theorem coprodLiftEquiv_apply (p : (R →+* S) × (ι → S)) : coprodLiftEquiv p = lift p.1 p.2 := by
  rfl

/-- Inverse evaluation of `FreeExtension.coprodLiftEquiv` restricting along `C` and `X`. -/
@[simp, grind =]
theorem coprodLiftEquiv_symm_apply (f : FreeExtension R ι →+* S) :
    coprodLiftEquiv.symm f = (f.comp C, fun x ↦ f (X x)) := by rfl

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `FreeExtension.coprodLiftEquiv`. Distinct from
`FreeRack.liftEquiv` (which witnesses the free-rack adjunction `(FreeRack α →◃ R) ≃ (α → R)` on
racks rather than the unital associative semiring coproduct `R *_{ℕ} ℕ⟨ι⟩`). -/
abbrev liftEquiv : ((R →+* S) × (ι → S)) ≃ (FreeExtension R ι →+* S) :=
  coprodLiftEquiv

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `FreeExtension.coprodLiftEquiv_apply`. -/
theorem liftEquiv_apply (p : (R →+* S) × (ι → S)) : liftEquiv p = lift p.1 p.2 :=
  coprodLiftEquiv_apply p

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `FreeExtension.coprodLiftEquiv_symm_apply`. -/
theorem liftEquiv_symm_apply (f : FreeExtension R ι →+* S) :
    liftEquiv.symm f = (f.comp C, fun x ↦ f (X x)) :=
  coprodLiftEquiv_symm_apply f

/-- Structural induction principle for `FreeExtension R ι`: any predicate holding on all scalars
`C r` and indeterminates `X x` and closed under `+` and `*` holds on all of `FreeExtension R ι`. -/
@[elab_as_elim]
theorem induction_on {motive : FreeExtension R ι → Prop} (p : FreeExtension R ι)
    (C : ∀ r : R, motive (FreeExtension.C r))
    (X : ∀ x : ι, motive (FreeExtension.X x))
    (add : ∀ p q : FreeExtension R ι, motive p → motive q → motive (p + q))
    (mul : ∀ p q : FreeExtension R ι, motive p → motive q → motive (p * q)) :
    motive p := by
  have hsurj : Function.Surjective (mkHom : FreeAlgebra ℕ (R ⊕ ι) →+* FreeExtension R ι) :=
    RingQuot.mkRingHom_surjective (Rel R ι)
  rcases hsurj p with ⟨a, rfl⟩
  induction a with
  | grade0 n => rw [mkHom_algebraMap_nat]; exact C n
  | grade1 z =>
    rcases z with r | x
    · rw [← C_eq_mkHom]; exact C r
    · rw [← X_eq_mkHom]; exact X x
  | mul _ _ ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb

/-- `FreeExtension R ι` is generated as a subsemiring by the images of `C` and `X`. -/
@[simp]
theorem adjoin_C_X_eq_top :
    Subsemiring.closure (Set.range (C : R →+* FreeExtension R ι) ∪
      Set.range (X : ι → FreeExtension R ι)) = ⊤ := by
  refine top_unique fun p hp_top ↦ ?_
  clear hp_top
  induction p using FreeExtension.induction_on with
  | C r => exact Subsemiring.subset_closure (Or.inl ⟨r, rfl⟩)
  | X x => exact Subsemiring.subset_closure (Or.inr ⟨x, rfl⟩)
  | add _ _ hp hq => exact add_mem hp hq
  | mul _ _ hp hq => exact mul_mem hp hq

end Universal

section SubringClosure

variable {R : Type u} {ι : Type v} [Ring R]

/-- When `R` is a ring, `FreeExtension R ι` is generated as a subring by the images of `C` and
`X`. -/
@[simp]
theorem subringClosure_C_X_eq_top :
    Subring.closure (Set.range (C : R →+* FreeExtension R ι) ∪
      Set.range (X : ι → FreeExtension R ι)) = ⊤ := by
  refine top_unique fun p hp_top ↦ ?_
  clear hp_top
  induction p using FreeExtension.induction_on with
  | C r => exact Subring.subset_closure (Or.inl ⟨r, rfl⟩)
  | X x => exact Subring.subset_closure (Or.inr ⟨x, rfl⟩)
  | add _ _ hp hq => exact add_mem hp hq
  | mul _ _ hp hq => exact mul_mem hp hq

end SubringClosure

/-! ### Evaluation, Substitution, and Faithfulness of Generators -/

section EvalAndSubst

variable {R : Type u} {ι : Type v} {κ : Type w} {μ : Type u₁} {S : Type v₁}
variable [Semiring R] [Semiring S]

/-- Canonical evaluation homomorphism `FreeExtension R ι →+* R` at an assignment `u : ι → R`. -/
def eval (u : ι → R) : FreeExtension R ι →+* R :=
  lift (RingHom.id R) u

/-- Definitional characterization of `FreeExtension.eval` via `FreeExtension.lift`. -/
theorem eval_def (u : ι → R) : eval u = lift (RingHom.id R) u := by rfl

@[simp, grind =] theorem eval_C (u : ι → R) (r : R) : eval u (C r) = r :=
  lift_C (RingHom.id R) u r

@[simp] theorem eval_comp_C (u : ι → R) : (eval u).comp C = RingHom.id R :=
  lift_comp_C (RingHom.id R) u

@[simp, grind =] theorem eval_X (u : ι → R) (x : ι) : eval u (X x) = u x :=
  lift_X (RingHom.id R) u x

/-- Every evaluation map `eval u` is a left inverse to `C : R →+* FreeExtension R ι`. -/
theorem C_leftInverse (u : ι → R) : Function.LeftInverse (eval u) (C : R →+* FreeExtension R ι) :=
  eval_C u

/-- The scalar inclusion `C : R →+* FreeExtension R ι` is unconditionally injective. -/
theorem C_injective : Function.Injective (C : R →+* FreeExtension R ι) := by
  intro r s hrs
  have hcomp : (eval (fun _ : ι ↦ (0 : R))).comp C = RingHom.id R := eval_comp_C _
  exact (DFunLike.congr_fun hcomp r).symm.trans <|
    (congrArg (eval (fun _ : ι ↦ (0 : R))) hrs).trans (DFunLike.congr_fun hcomp s)

@[simp, grind =] theorem C_inj {r s : R} : (C r : FreeExtension R ι) = C s ↔ r = s :=
  C_injective.eq_iff

@[simp, grind =] theorem C_eq_zero_iff {r : R} : (C r : FreeExtension R ι) = 0 ↔ r = 0 :=
  map_eq_zero_iff C C_injective

@[simp, grind =] theorem C_eq_one_iff {r : R} : (C r : FreeExtension R ι) = 1 ↔ r = 1 :=
  map_eq_one_iff C C_injective

/-- `FreeExtension R ι` is a subsingleton whenever `R` is a subsingleton. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (FreeExtension R ι) :=
  subsingleton_of_zero_eq_one <| by
    rw [← map_zero C, ← map_one C, Subsingleton.elim (0 : R) 1]

/-- `FreeExtension R ι` is nontrivial whenever `R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (FreeExtension R ι) := C_injective.nontrivial

/-- `FreeExtension R ι` is nontrivial if and only if `R` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (FreeExtension R ι) ↔ Nontrivial R := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩; contrapose! h; infer_instance

/-- Over a nontrivial semiring `R`, the indeterminate map `X : ι → FreeExtension R ι` is
injective. -/
theorem X_injective [Nontrivial R] : Function.Injective (X : ι → FreeExtension R ι) := by
  classical
  intro x y hxy
  by_contra hne
  have h1 : eval (fun z : ι ↦ if z = x then (1 : R) else 0) (X x) = 1 := by simp
  have h0 : eval (fun z : ι ↦ if z = x then (1 : R) else 0) (X y) = 0 := by simp [Ne.symm hne]
  rw [hxy] at h1
  exact one_ne_zero (h1.symm.trans h0)

@[simp, grind =] theorem X_inj [Nontrivial R] {x y : ι} :
    (X x : FreeExtension R ι) = X y ↔ x = y := X_injective.eq_iff

/-- Over a nontrivial semiring `R`, no indeterminate `X x` equals any scalar `C r`. -/
@[simp]
theorem X_ne_C [Nontrivial R] (x : ι) (r : R) : (X x : FreeExtension R ι) ≠ C r := by
  intro h
  have h0 : (0 : R) = r := by simpa using congrArg (eval (fun _ : ι ↦ (0 : R))) h
  have h1 : (1 : R) = r := by simpa using congrArg (eval (fun _ : ι ↦ (1 : R))) h
  exact zero_ne_one (h0.trans h1.symm)

@[simp] theorem C_ne_X [Nontrivial R] (r : R) (x : ι) : (C r : FreeExtension R ι) ≠ X x :=
  (X_ne_C x r).symm

@[simp] theorem X_ne_zero [Nontrivial R] (x : ι) : (X x : FreeExtension R ι) ≠ 0 := by
  simpa using X_ne_C x (0 : R)

@[simp] theorem X_ne_one [Nontrivial R] (x : ι) : (X x : FreeExtension R ι) ≠ 1 := by
  simpa using X_ne_C x (1 : R)

/-- Polynomial substitution homomorphism `FreeExtension R ι →+* FreeExtension R κ` fixing scalars
`C r` and sending each indeterminate `X x` to `σ x`. -/
def subst (σ : ι → FreeExtension R κ) : FreeExtension R ι →+* FreeExtension R κ := lift C σ

/-- Definitional characterization of `FreeExtension.subst` via `FreeExtension.lift`. -/
theorem subst_def (σ : ι → FreeExtension R κ) : subst σ = lift C σ := by rfl

@[simp, grind =] theorem subst_C (σ : ι → FreeExtension R κ) (r : R) : subst σ (C r) = C r :=
  lift_C C σ r

@[simp] theorem subst_comp_C (σ : ι → FreeExtension R κ) : (subst σ).comp C = C := lift_comp_C C σ

@[simp, grind =]
theorem subst_X (σ : ι → FreeExtension R κ) (x : ι) : subst σ (X x) = σ x := lift_X C σ x

/-- Substituting the generators `X` themselves yields the identity homomorphism. -/
@[simp]
theorem subst_X_self : subst (X : ι → FreeExtension R ι) = RingHom.id (FreeExtension R ι) :=
  lift_C_X

/-- Interaction of `FreeExtension.lift` with `FreeExtension.subst`. -/
@[simp]
theorem lift_comp_subst (φ : R →+* S) (v : κ → S) (σ : ι → FreeExtension R κ) :
    (lift φ v).comp (subst σ) = lift φ (lift φ v ∘ σ) := by ext a <;> simp

/-- Composition of two polynomial substitutions. -/
@[simp]
theorem subst_comp (τ : κ → FreeExtension R μ) (σ : ι → FreeExtension R κ) :
    (subst τ).comp (subst σ) = subst (subst τ ∘ σ) :=
  lift_comp_subst C τ σ

/-- Chain rule for evaluating a substituted polynomial (bundled form). -/
@[simp]
theorem eval_comp_subst (u : κ → R) (σ : ι → FreeExtension R κ) :
    (eval u).comp (subst σ) = eval (eval u ∘ σ) :=
  lift_comp_subst (RingHom.id R) u σ

/-- Chain rule for evaluating a substituted polynomial (pointwise form). -/
@[simp, grind =]
theorem eval_subst (u : κ → R) (σ : ι → FreeExtension R κ) (p : FreeExtension R ι) :
    eval u (subst σ p) = eval (eval u ∘ σ) p :=
  DFunLike.congr_fun (eval_comp_subst u σ) p

end EvalAndSubst

/-! ### Bifunctoriality, Congruence, Opposite Symmetry, and Iterated Extensions -/

section Functoriality

variable {R : Type u₁} {ι : Type v₁} {S : Type u₂} {κ : Type v₂} {T : Type u₃} {μ : Type v₃}
variable [Semiring R] [Semiring S] [Semiring T]

/-- Bifunctorial pushforward homomorphism `FreeExtension R ι →+* FreeExtension S κ` induced by a
semiring homomorphism `f : R →+* S` and a set map `g : ι → κ`. -/
def map (f : R →+* S) (g : ι → κ) : FreeExtension R ι →+* FreeExtension S κ :=
  lift (C.comp f) (fun x ↦ X (g x))

/-- Definitional characterization of `FreeExtension.map` via `FreeExtension.lift`. -/
theorem map_def (f : R →+* S) (g : ι → κ) : map f g = lift (C.comp f) (fun x ↦ X (g x)) := by rfl

@[simp, grind =]
theorem map_C (f : R →+* S) (g : ι → κ) (r : R) : map f g (C r) = C (f r) :=
  lift_C (C.comp f) (fun x ↦ X (g x)) r

@[simp, grind =]
theorem map_X (f : R →+* S) (g : ι → κ) (x : ι) : map f g (X x) = X (g x) :=
  lift_X (C.comp f) (fun x ↦ X (g x)) x

/-- `FreeExtension.map` preserves identity morphisms. -/
@[simp]
theorem map_id : map (RingHom.id R) (id : ι → ι) = RingHom.id (FreeExtension R ι) := by
  ext a <;> simp

/-- `FreeExtension.map` preserves composition of morphisms. -/
@[simp]
theorem map_comp (f₂ : S →+* T) (f₁ : R →+* S) (g₂ : κ → μ) (g₁ : ι → κ) :
    (map f₂ g₂).comp (map f₁ g₁) = map (f₂.comp f₁) (g₂ ∘ g₁) := by ext a <;> simp

@[simp]
theorem map_map (f₂ : S →+* T) (f₁ : R →+* S) (g₂ : κ → μ) (g₁ : ι → κ)
    (p : FreeExtension R ι) :
    map f₂ g₂ (map f₁ g₁ p) = map (f₂.comp f₁) (g₂ ∘ g₁) p :=
  DFunLike.congr_fun (map_comp f₂ f₁ g₂ g₁) p

/-- Pre-composing `FreeExtension.lift` with `FreeExtension.map`. -/
@[simp]
theorem lift_comp_map (φ : S →+* T) (v : κ → T) (f : R →+* S) (g : ι → κ) :
    (lift φ v).comp (map f g) = lift (φ.comp f) (v ∘ g) := by ext a <;> simp

@[simp, grind =]
theorem lift_map (φ : S →+* T) (v : κ → T) (f : R →+* S) (g : ι → κ) (p : FreeExtension R ι) :
    lift φ v (map f g p) = lift (φ.comp f) (v ∘ g) p :=
  DFunLike.congr_fun (lift_comp_map φ v f g) p

/-- Evaluating a mapped polynomial `map f g p` at `u : κ → S` equals `lift f (u ∘ g) p`. -/
@[simp, grind =]
theorem eval_map (f : R →+* S) (g : ι → κ) (u : κ → S) (p : FreeExtension R ι) :
    eval u (map f g p) = lift f (u ∘ g) p :=
  lift_map (RingHom.id S) u f g p

/-- If `f : R →+* S` and `g : ι → κ` are surjective, then `map f g` is surjective. -/
theorem map_surjective {f : R →+* S} {g : ι → κ} (hf : Function.Surjective f)
    (hg : Function.Surjective g) : Function.Surjective (map f g) := by
  intro q
  induction q using FreeExtension.induction_on with
  | C s => rcases hf s with ⟨r, rfl⟩; exact ⟨C r, map_C f g r⟩
  | X y => rcases hg y with ⟨x, rfl⟩; exact ⟨X x, map_X f g x⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₁, rfl⟩; rcases ih₂ with ⟨p₂, rfl⟩
    exact ⟨p₁ + p₂, map_add (map f g) p₁ p₂⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₁, rfl⟩; rcases ih₂ with ⟨p₂, rfl⟩
    exact ⟨p₁ * p₂, map_mul (map f g) p₁ p₂⟩

/-- Congruence isomorphism `FreeExtension R ι ≃+* FreeExtension S κ` induced by `eR : R ≃+* S` and
`eX : ι ≃ κ`. -/
def congr (eR : R ≃+* S) (eX : ι ≃ κ) : FreeExtension R ι ≃+* FreeExtension S κ :=
  RingEquiv.ofRingHom (map eR.toRingHom eX) (map eR.symm.toRingHom eX.symm)
    (by ext a <;> simp) (by ext a <;> simp)

@[simp, grind =]
theorem congr_apply (eR : R ≃+* S) (eX : ι ≃ κ) (p : FreeExtension R ι) :
    congr eR eX p = map eR.toRingHom eX p := by rfl

@[simp, grind =]
theorem congr_symm_apply (eR : R ≃+* S) (eX : ι ≃ κ) (q : FreeExtension S κ) :
    (congr eR eX).symm q = map eR.symm.toRingHom eX.symm q := by rfl

/-- The inverse of `FreeExtension.congr` is obtained by inverting both component equivalences. -/
theorem congr_symm (eR : R ≃+* S) (eX : ι ≃ κ) :
    (congr eR eX).symm = congr eR.symm eX.symm := by rfl

/-- `FreeExtension.congr` sends identity equivalences to `RingEquiv.refl`. -/
@[simp]
theorem congr_refl :
    congr (RingEquiv.refl R) (Equiv.refl ι) = RingEquiv.refl (FreeExtension R ι) := by ext p; simp

/-- `FreeExtension.congr` respects composition of equivalences. -/
theorem congr_trans (eR₁ : R ≃+* S) (eX₁ : ι ≃ κ) (eR₂ : S ≃+* T) (eX₂ : κ ≃ μ) :
    (congr eR₁ eX₁).trans (congr eR₂ eX₂) = congr (eR₁.trans eR₂) (eX₁.trans eX₂) := by
  ext p; simp [RingEquiv.coe_trans]

end Functoriality

section OppositeAndIterated

variable {R : Type u} {ι : Type v} {κ : Type w} [Semiring R]

private def scalarToOpposite : R →+* (FreeExtension Rᵐᵒᵖ ι)ᵐᵒᵖ where
  toFun r := MulOpposite.op (C (MulOpposite.op r))
  map_one' := by simp
  map_mul' r s := by simp [← MulOpposite.op_mul, ← map_mul]
  map_zero' := by simp
  map_add' r s := by simp

private def scalarFromOpposite : Rᵐᵒᵖ →+* (FreeExtension R ι)ᵐᵒᵖ where
  toFun r := MulOpposite.op (C (MulOpposite.unop r))
  map_one' := by simp
  map_mul' r s := by simp [← MulOpposite.op_mul, ← map_mul]
  map_zero' := by simp
  map_add' r s := by simp

private def toOppositeHom : FreeExtension R ι →+* (FreeExtension Rᵐᵒᵖ ι)ᵐᵒᵖ :=
  lift scalarToOpposite (fun x ↦ MulOpposite.op (X x))

private def fromOppositeHom : FreeExtension Rᵐᵒᵖ ι →+* (FreeExtension R ι)ᵐᵒᵖ :=
  lift scalarFromOpposite (fun x ↦ MulOpposite.op (X x))

@[simp] private theorem toOppositeHom_C (r : R) :
    toOppositeHom (C r : FreeExtension R ι) = MulOpposite.op (C (MulOpposite.op r)) :=
  lift_C _ _ r

@[simp] private theorem toOppositeHom_X (x : ι) :
    toOppositeHom (X x : FreeExtension R ι) = MulOpposite.op (X x) := lift_X _ _ x

@[simp] private theorem fromOppositeHom_C (r : Rᵐᵒᵖ) :
    fromOppositeHom (C r : FreeExtension Rᵐᵒᵖ ι) = MulOpposite.op (C (MulOpposite.unop r)) :=
  lift_C _ _ r

@[simp] private theorem fromOppositeHom_X (x : ι) :
    fromOppositeHom (X x : FreeExtension Rᵐᵒᵖ ι) = MulOpposite.op (X x) := lift_X _ _ x

private def unopRingHom {A B : Type*} [Semiring A] [Semiring B] (f : A →+* Bᵐᵒᵖ) : Aᵐᵒᵖ →+* B where
  toFun a := MulOpposite.unop (f (MulOpposite.unop a))
  map_one' := by simp
  map_mul' a b := by simp [MulOpposite.unop_mul]
  map_zero' := by simp
  map_add' a b := by simp

@[simp] private theorem unopRingHom_apply {A B : Type*} [Semiring A] [Semiring B] (f : A →+* Bᵐᵒᵖ)
    (a : Aᵐᵒᵖ) : unopRingHom f a = MulOpposite.unop (f (MulOpposite.unop a)) := rfl

/-- Canonical semiring isomorphism `(FreeExtension R ι)ᵐᵒᵖ ≃+* FreeExtension Rᵐᵒᵖ ι` reversing
multiplication order across scalars and indeterminates. -/
def mulOppositeEquiv : (FreeExtension R ι)ᵐᵒᵖ ≃+* FreeExtension Rᵐᵒᵖ ι :=
  RingEquiv.ofRingHom (unopRingHom toOppositeHom) fromOppositeHom
    (hom_ext' (fun r ↦ by simp) (fun x ↦ by simp))
    (RingHom.ext fun q ↦ by
      induction q using MulOpposite.rec' with
      | h p =>
        simp only [RingHom.comp_apply, RingHom.id_apply, unopRingHom_apply, MulOpposite.unop_op]
        induction p using FreeExtension.induction_on with
        | C r => simp
        | X x => simp
        | add _ _ hp hq => simp [hp, hq, MulOpposite.op_add]
        | mul _ _ hp hq => simp [MulOpposite.unop_mul, hp, hq, ← MulOpposite.op_mul])

/-- Image of `op (C r)` under `FreeExtension.mulOppositeEquiv`. -/
@[simp, grind =]
theorem mulOppositeEquiv_op_C (r : R) :
    mulOppositeEquiv (MulOpposite.op (C r : FreeExtension R ι)) = C (MulOpposite.op r) := by
  simp [mulOppositeEquiv]

/-- Image of `op (X x)` under `FreeExtension.mulOppositeEquiv`. -/
@[simp, grind =]
theorem mulOppositeEquiv_op_X (x : ι) :
    mulOppositeEquiv (MulOpposite.op (X x : FreeExtension R ι)) = X x := by simp [mulOppositeEquiv]

@[simp, grind =]
theorem mulOppositeEquiv_symm_C (r : Rᵐᵒᵖ) :
    (mulOppositeEquiv : (FreeExtension R ι)ᵐᵒᵖ ≃+* _).symm (C r) =
      MulOpposite.op (C (MulOpposite.unop r)) := by simp [mulOppositeEquiv]

@[simp, grind =]
theorem mulOppositeEquiv_symm_X (x : ι) :
    (mulOppositeEquiv : (FreeExtension R ι)ᵐᵒᵖ ≃+* _).symm (X x) = MulOpposite.op (X x) := by
  simp [mulOppositeEquiv]

/-- When `ι` is empty, `FreeExtension R ι` is canonically isomorphic to `R`. -/
def isEmptyEquiv [IsEmpty ι] : FreeExtension R ι ≃+* R :=
  RingEquiv.ofRingHom (eval isEmptyElim) C (eval_comp_C isEmptyElim)
    (hom_ext' (fun r ↦ by simp) fun x ↦ isEmptyElim x)

@[simp, grind =]
theorem isEmptyEquiv_apply [IsEmpty ι] (p : FreeExtension R ι) :
    isEmptyEquiv p = eval isEmptyElim p := by rfl

@[simp, grind =]
theorem isEmptyEquiv_symm_apply [IsEmpty ι] (r : R) :
    (isEmptyEquiv : FreeExtension R ι ≃+* R).symm r = C r := by rfl

/-- Iterated extension isomorphism: adjoining `ι ⊕ κ` in one step is canonically isomorphic to
adjoining `ι` over `R` and then adjoining `κ` over `FreeExtension R ι`. -/
def sumEquiv : FreeExtension R (ι ⊕ κ) ≃+* FreeExtension (FreeExtension R ι) κ :=
  RingEquiv.ofRingHom
    (lift (C.comp C) (Sum.elim (fun x ↦ C (X x)) X))
    (lift (lift C (fun x ↦ X (Sum.inl x))) (fun y ↦ X (Sum.inr y)))
    (hom_ext'
      (fun p ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply, lift_C]
        induction p using FreeExtension.induction_on with
        | C r => simp
        | X x => simp
        | add _ _ hp hq => simp [hp, hq]
        | mul _ _ hp hq => simp [hp, hq])
      (fun y ↦ by simp))
    (hom_ext' (fun r ↦ by simp) fun z ↦ by rcases z with x | y <;> simp)

@[simp, grind =]
theorem sumEquiv_C (r : R) : (sumEquiv (C r : FreeExtension R (ι ⊕ κ))) = C (C r) := by
  simp [sumEquiv]

@[simp, grind =]
theorem sumEquiv_X_inl (x : ι) :
    (sumEquiv (X (Sum.inl x) : FreeExtension R (ι ⊕ κ))) = C (X x) := by simp [sumEquiv]

@[simp, grind =]
theorem sumEquiv_X_inr (y : κ) :
    (sumEquiv (X (Sum.inr y) : FreeExtension R (ι ⊕ κ))) = X y := by simp [sumEquiv]

@[simp, grind =]
theorem sumEquiv_symm_C_C (r : R) :
    (sumEquiv : FreeExtension R (ι ⊕ κ) ≃+* _).symm (C (C r)) = C r := by simp [sumEquiv]

@[simp, grind =]
theorem sumEquiv_symm_C_X (x : ι) :
    (sumEquiv : FreeExtension R (ι ⊕ κ) ≃+* _).symm (C (X x)) = X (Sum.inl x) := by
  simp [sumEquiv]

@[simp, grind =]
theorem sumEquiv_symm_X (y : κ) :
    (sumEquiv : FreeExtension R (ι ⊕ κ) ≃+* _).symm (X y) = X (Sum.inr y) := by simp [sumEquiv]

end OppositeAndIterated

/-! ### Finite Variable Support -/

section FiniteSupport

variable {R : Type u} {ι : Type v} [Semiring R]

/-- Universal finite variable support: every element `p : FreeExtension R ι` depends on only a
finite subset `s : Finset ι` under arbitrary semiring lifts `lift φ u`, with no decidable-equality
assumption on `ι`. -/
theorem exists_finset_lift_eq_of_eqOn (p : FreeExtension R ι) :
    ∃ s : Finset ι, ∀ {S : Type u₁} [Semiring S] (φ : R →+* S) (u v : ι → S),
      (∀ x ∈ s, u x = v x) → lift φ u p = lift φ v p := by
  classical
  induction p using FreeExtension.induction_on with
  | C r => exact ⟨∅, fun φ u v _ ↦ by simp⟩
  | X x => exact ⟨{x}, fun φ u v h ↦ by simp [h x (Finset.mem_singleton_self x)]⟩
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁⟩; rcases ih₂ with ⟨s₂, hs₂⟩
    refine ⟨s₁ ∪ s₂, fun φ u v h ↦ ?_⟩
    simp only [map_add]
    rw [hs₁ φ u v (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      hs₂ φ u v (fun x hx ↦ h x (Finset.mem_union_right _ hx))]
  | mul p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁⟩; rcases ih₂ with ⟨s₂, hs₂⟩
    refine ⟨s₁ ∪ s₂, fun φ u v h ↦ ?_⟩
    simp only [map_mul]
    rw [hs₁ φ u v (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      hs₂ φ u v (fun x hx ↦ h x (Finset.mem_union_right _ hx))]

/-- Finite variable support for `FreeExtension.eval`: every `p : FreeExtension R ι` has a finite
subset `s : Finset ι` such that `eval u p = eval v p` whenever `u` and `v` agree on `s`. -/
theorem exists_finset_eval_eq_of_eqOn (p : FreeExtension R ι) :
    ∃ s : Finset ι, ∀ u v : ι → R, (∀ x ∈ s, u x = v x) → eval u p = eval v p := by
  obtain ⟨s, hs⟩ := exists_finset_lift_eq_of_eqOn.{u, v, u} p
  exact ⟨s, fun u v h ↦ hs (RingHom.id R) u v h⟩

/-- Finite variable support for `FreeExtension.subst`: every `p : FreeExtension R ι` has a finite
subset `s : Finset ι` such that `subst σ p = subst τ p` whenever `σ` and `τ` agree on `s`,
uniformly over all target indeterminate types `κ`. -/
theorem exists_finset_subst_eq_of_eqOn (p : FreeExtension R ι) :
    ∃ s : Finset ι, ∀ {κ : Type w} (σ τ : ι → FreeExtension R κ),
      (∀ x ∈ s, σ x = τ x) → subst σ p = subst τ p := by
  obtain ⟨s, hs⟩ := exists_finset_lift_eq_of_eqOn.{u, v, max u w} p
  exact ⟨s, fun {_} σ τ h ↦ hs C σ τ h⟩

end FiniteSupport

/-! ### Comparison with Central Free Algebras and Noncommutative Separation -/

section CommSemiring

variable {R : Type u} {ι : Type v} [CommSemiring R]

/-- Canonical comparison homomorphism `FreeExtension R ι →+* FreeAlgebra R ι` when `R` is a
commutative semiring, quotienting by centrality of scalars. -/
def toFreeAlgebra : FreeExtension R ι →+* FreeAlgebra R ι :=
  lift (algebraMap R (FreeAlgebra R ι)) (FreeAlgebra.ι R)

/-- Definitional characterization of `FreeExtension.toFreeAlgebra` via `FreeExtension.lift`. -/
theorem toFreeAlgebra_def :
    (toFreeAlgebra : FreeExtension R ι →+* FreeAlgebra R ι) =
      lift (algebraMap R (FreeAlgebra R ι)) (FreeAlgebra.ι R) := by rfl

@[simp, grind =]
theorem toFreeAlgebra_C (r : R) :
    toFreeAlgebra (C r : FreeExtension R ι) = algebraMap R (FreeAlgebra R ι) r :=
  lift_C (algebraMap R (FreeAlgebra R ι)) (FreeAlgebra.ι R) r

@[simp, grind =]
theorem toFreeAlgebra_X (x : ι) :
    toFreeAlgebra (X x : FreeExtension R ι) = FreeAlgebra.ι R x :=
  lift_X (algebraMap R (FreeAlgebra R ι)) (FreeAlgebra.ι R) x

/-- The comparison homomorphism `toFreeAlgebra : FreeExtension R ι →+* FreeAlgebra R ι` is always
surjective. -/
theorem toFreeAlgebra_surjective :
    Function.Surjective (toFreeAlgebra : FreeExtension R ι →+* FreeAlgebra R ι) := by
  intro a
  induction a with
  | grade0 r => exact ⟨C r, toFreeAlgebra_C r⟩
  | grade1 x => exact ⟨X x, toFreeAlgebra_X x⟩
  | mul _ _ iha ihb =>
    rcases iha with ⟨pa, rfl⟩; rcases ihb with ⟨pb, rfl⟩
    exact ⟨pa * pb, map_mul toFreeAlgebra pa pb⟩
  | add _ _ iha ihb =>
    rcases iha with ⟨pa, rfl⟩; rcases ihb with ⟨pb, rfl⟩
    exact ⟨pa + pb, map_add toFreeAlgebra pa pb⟩

/-- Evaluating `FreeAlgebra.lift R u` along `toFreeAlgebra` recovers `FreeExtension.eval u`. -/
@[simp, grind =]
theorem lift_toFreeAlgebra (u : ι → R) (p : FreeExtension R ι) :
    FreeAlgebra.lift R u (toFreeAlgebra p) = eval u p := by
  have h : (FreeAlgebra.lift R u).toRingHom.comp toFreeAlgebra = eval u := by ext a <;> simp
  exact DFunLike.congr_fun h p

private def ofCentralScalarsHom (hcomm : ∀ (r : R) (p : FreeExtension R ι), Commute (C r) p) :
    FreeAlgebra R ι →+* FreeExtension R ι :=
  let alg : Algebra R (FreeExtension R ι) := C.toAlgebra' fun r p ↦ hcomm r p
  (@FreeAlgebra.lift R ι _ (FreeExtension R ι) _ alg X).toRingHom

private theorem ofCentralScalarsHom_algebraMap
    (hcomm : ∀ (r : R) (p : FreeExtension R ι), Commute (C r) p) (r : R) :
    ofCentralScalarsHom hcomm (algebraMap R (FreeAlgebra R ι) r) = C r :=
  @AlgHom.commutes R (FreeAlgebra R ι) (FreeExtension R ι) _ _ _ _ (C.toAlgebra' hcomm)
    (@FreeAlgebra.lift R ι _ _ _ (C.toAlgebra' hcomm) X) r

private theorem ofCentralScalarsHom_ι
    (hcomm : ∀ (r : R) (p : FreeExtension R ι), Commute (C r) p) (x : ι) :
    ofCentralScalarsHom hcomm (FreeAlgebra.ι R x) = X x :=
  @FreeAlgebra.lift_ι_apply R ι _ _ _ (C.toAlgebra' hcomm) X x

/-- Whenever every scalar `C r` commutes with all elements of `FreeExtension R ι`, `toFreeAlgebra`
upgrades to a semiring isomorphism `FreeExtension R ι ≃+* FreeAlgebra R ι`. -/
def equivFreeAlgebraOfCommute (hcomm : ∀ (r : R) (p : FreeExtension R ι), Commute (C r) p) :
    FreeExtension R ι ≃+* FreeAlgebra R ι :=
  RingEquiv.ofRingHom toFreeAlgebra (ofCentralScalarsHom hcomm)
    (RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      induction a with
      | grade0 r => rw [ofCentralScalarsHom_algebraMap, toFreeAlgebra_C]
      | grade1 x => rw [ofCentralScalarsHom_ι, toFreeAlgebra_X]
      | mul _ _ ha hb => simp [ha, hb]
      | add _ _ ha hb => simp [ha, hb])
    (hom_ext'
      (fun r ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply, toFreeAlgebra_C,
          ofCentralScalarsHom_algebraMap])
      (fun x ↦ by
        simp only [RingHom.comp_apply, RingHom.id_apply, toFreeAlgebra_X,
          ofCentralScalarsHom_ι]))

@[simp, grind =]
theorem equivFreeAlgebraOfCommute_apply
    (hcomm : ∀ (r : R) (p : FreeExtension R ι), Commute (C r) p) (p : FreeExtension R ι) :
    equivFreeAlgebraOfCommute hcomm p = toFreeAlgebra p := by rfl

/-- If `Nat.cast : ℕ → R` is surjective onto a commutative semiring `R`, then `toFreeAlgebra` is a
semiring isomorphism `FreeExtension R ι ≃+* FreeAlgebra R ι`. -/
def equivFreeAlgebraOfSurjectiveNatCast (hR : Function.Surjective (Nat.cast : ℕ → R)) :
    FreeExtension R ι ≃+* FreeAlgebra R ι :=
  equivFreeAlgebraOfCommute fun r p ↦ by rcases hR r with ⟨n, rfl⟩; exact commute_C_natCast n p

@[simp, grind =]
theorem equivFreeAlgebraOfSurjectiveNatCast_apply (hR : Function.Surjective (Nat.cast : ℕ → R))
    (p : FreeExtension R ι) :
    equivFreeAlgebraOfSurjectiveNatCast hR p = toFreeAlgebra p := by rfl

/-- Canonical semiring isomorphism `FreeExtension ℕ ι ≃+* FreeAlgebra ℕ ι`. -/
def natEquivFreeAlgebra : FreeExtension ℕ ι ≃+* FreeAlgebra ℕ ι :=
  equivFreeAlgebraOfSurjectiveNatCast fun n ↦ ⟨n, Nat.cast_id n⟩

@[simp, grind =]
theorem natEquivFreeAlgebra_apply (p : FreeExtension ℕ ι) :
    natEquivFreeAlgebra p = toFreeAlgebra p := by rfl

end CommSemiring

section CommRing

variable {R : Type u} {ι : Type v} [CommRing R]

/-- If `Int.cast : ℤ → R` is surjective onto a commutative ring `R`, then `toFreeAlgebra` is a
ring isomorphism `FreeExtension R ι ≃+* FreeAlgebra R ι`. -/
def equivFreeAlgebraOfSurjectiveIntCast (hR : Function.Surjective (Int.cast : ℤ → R)) :
    FreeExtension R ι ≃+* FreeAlgebra R ι :=
  equivFreeAlgebraOfCommute fun r p ↦ by rcases hR r with ⟨z, rfl⟩; exact commute_C_intCast z p

@[simp, grind =]
theorem equivFreeAlgebraOfSurjectiveIntCast_apply (hR : Function.Surjective (Int.cast : ℤ → R))
    (p : FreeExtension R ι) :
    equivFreeAlgebraOfSurjectiveIntCast hR p = toFreeAlgebra p := by rfl

/-- Canonical ring isomorphism `FreeExtension ℤ ι ≃+* FreeAlgebra ℤ ι`. -/
def intEquivFreeAlgebra : FreeExtension ℤ ι ≃+* FreeAlgebra ℤ ι :=
  equivFreeAlgebraOfSurjectiveIntCast fun z ↦ ⟨z, Int.cast_id⟩

@[simp, grind =]
theorem intEquivFreeAlgebra_apply (p : FreeExtension ℤ ι) :
    intEquivFreeAlgebra p = toFreeAlgebra p := by rfl

/-- Canonical ring isomorphism `FreeExtension (ZMod n) ι ≃+* FreeAlgebra (ZMod n) ι`. -/
def zmodEquivFreeAlgebra (n : ℕ) : FreeExtension (ZMod n) ι ≃+* FreeAlgebra (ZMod n) ι :=
  equivFreeAlgebraOfSurjectiveIntCast ZMod.intCast_surjective

@[simp, grind =]
theorem zmodEquivFreeAlgebra_apply (n : ℕ) (p : FreeExtension (ZMod n) ι) :
    zmodEquivFreeAlgebra n p = toFreeAlgebra p := by rfl

end CommRing

section SeparationWitnesses

private theorem matrix_single_00_mul_01_ne_reverse :
    (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) *
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2)) ≠
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2) *
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) := by
  intro h; have h01 := congrFun (congrFun h 0) 1; simp at h01

/-- Over `Matrix (Fin 2) (Fin 2) (ZMod 2)`, the scalar `C (Matrix.single 0 0 1)` does not commute
with the single indeterminate `X ()` in `FreeExtension (Matrix (Fin 2) (Fin 2) (ZMod 2)) Unit`. -/
theorem C_single_mul_X_ne_X_mul_C_single :
    (C (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2)) * X () :
      FreeExtension (Matrix (Fin 2) (Fin 2) (ZMod 2)) Unit) ≠
    X () * C (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2)) := by
  intro h
  apply matrix_single_00_mul_01_ne_reverse
  simpa using congrArg (eval (fun _ : Unit ↦ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2))) h

/-- Over `ZMod 2`, two distinct indeterminates `X false` and `X true` do not commute in
`FreeExtension (ZMod 2) Bool`. -/
theorem X_false_mul_X_true_ne :
    (X false * X true : FreeExtension (ZMod 2) Bool) ≠ X true * X false := by
  intro h
  apply matrix_single_00_mul_01_ne_reverse
  let φ : ZMod 2 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    algebraMap (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))
  let v : Bool → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun b ↦
    if b then Matrix.single 0 1 1 else Matrix.single 0 0 1
  simpa [v] using congrArg (lift φ v) h

/-- Even over the finite commutative ring `Fin 2 → ZMod 2`, the scalar `C (Pi.single 0 1)` does
not commute with the single indeterminate `X ()` in `FreeExtension (Fin 2 → ZMod 2) Unit`. -/
theorem C_piSingle_mul_X_ne_X_mul_C_piSingle :
    (C (Pi.single (0 : Fin 2) (1 : ZMod 2)) * X () :
      FreeExtension (Fin 2 → ZMod 2) Unit) ≠
    X () * C (Pi.single (0 : Fin 2) (1 : ZMod 2)) := by
  intro h
  apply matrix_single_00_mul_01_ne_reverse
  have hdiag : Matrix.diagonalRingHom (Fin 2) (ZMod 2) (Pi.single 0 1) =
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2) := Matrix.diagonal_single 0 1
  have hev := congrArg
    (lift (Matrix.diagonalRingHom (Fin 2) (ZMod 2))
      (fun _ : Unit ↦ Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ZMod 2))) h
  simpa [hdiag] using hev

/-- Over the finite commutative ring `Fin 2 → ZMod 2`, the canonical comparison surjection
`toFreeAlgebra` onto the central free algebra is not injective. -/
theorem not_injective_toFreeAlgebra :
    ¬ Function.Injective
      (toFreeAlgebra : FreeExtension (Fin 2 → ZMod 2) Unit →+*
        FreeAlgebra (Fin 2 → ZMod 2) Unit) := by
  intro hinj
  apply C_piSingle_mul_X_ne_X_mul_C_piSingle
  apply hinj
  simp [Algebra.commutes]

end SeparationWitnesses

end FreeExtension

end PaperLib
