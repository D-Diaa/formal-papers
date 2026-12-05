module

public import PaperLib.Algebra.NonAssociative.Bol.Enveloping
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Pseudoderivations, Mikheev Enveloping Lie Algebras, and Induced Invariant Forms

Algebraic theory of pseudoderivations, Mikheev's enveloping Lie algebra $\mathfrak{E}(T)$, the
standard enveloping Lie algebra $\mathfrak{g} = T \oplus \mathfrak{h}$, and $\Phi$-form splitting
exact sequences for left Bol algebras over arbitrary commutative rings:

1. **Pseudoderivations and inner ideal**: `PaperLib.BolAlgebra.Pseudoderivation`,
   `PaperLib.BolAlgebra.Pseudoderivation.instLieAlgebra`,
   `PaperLib.BolAlgebra.innerPseudoderivation`, `PaperLib.BolAlgebra.innerTensorMap`,
   `PaperLib.BolAlgebra.innerSubmodule`, and `PaperLib.BolAlgebra.pderSubalgebra`.
2. **Mikheev and standard enveloping Lie algebras**: `PaperLib.BolAlgebra.BolEnvelopingLie`,
   `PaperLib.BolAlgebra.BolEnvelopingLie.instLieAlgebra`, `PaperLib.BolAlgebra.toLTSEnvelope`,
   `PaperLib.BolAlgebra.standardEnvelopingLie`, `PaperLib.BolAlgebra.standardToLTSEnvelope`,
   `PaperLib.BolAlgebra.surjective_standardToLTSEnvelope`,
   `PaperLib.BolAlgebra.standardEnvelopeForm`, and `PaperLib.BolAlgebra.bolEnvelopeForm`.
3. **Pseudoderivation $\Phi$-forms and splitting exact sequence**:
   `PaperLib.BolAlgebra.phiBilinForm_isLeftInvariant`,
   `PaperLib.BolAlgebra.phiBilinForm_isRightInvariant`,
   `PaperLib.BolAlgebra.phiBilinForm_isMulAssociative_iff`, `PaperLib.BolAlgebra.phiPderMap`,
   `PaperLib.BolAlgebra.pderSkewSubmodule`, `PaperLib.BolAlgebra.exact_pderSkew_phiPderMap`,
   `PaperLib.BolAlgebra.quotientPderSkewEquivRange`,
   `PaperLib.BolAlgebra.exists_pderSkewSplitEquiv`, and
   `PaperLib.BolAlgebra.pderSkewSplitEquiv`.

## Main declarations

* `PaperLib.BolAlgebra.Pseudoderivation`, `PaperLib.BolAlgebra.innerPseudoderivation`,
  `PaperLib.BolAlgebra.innerTensorMap`, `PaperLib.BolAlgebra.innerSubmodule`,
  `PaperLib.BolAlgebra.pderSubalgebra`,
  `PaperLib.BolAlgebra.pderSubalgebra_le_ltsDerivSubalgebra`
* `PaperLib.BolAlgebra.BolEnvelopingLie`, `PaperLib.BolAlgebra.toLTSEnvelope`,
  `PaperLib.BolAlgebra.standardEnvelopingLie`, `PaperLib.BolAlgebra.standardToLTSEnvelope`,
  `PaperLib.BolAlgebra.surjective_standardToLTSEnvelope`,
  `PaperLib.BolAlgebra.toLTSEnvelopeOfInner`, `PaperLib.BolAlgebra.standardEnvelopeForm`,
  `PaperLib.BolAlgebra.bolEnvelopeForm`
* `PaperLib.BolAlgebra.phiBilinForm_isLeftInvariant`,
  `PaperLib.BolAlgebra.phiBilinForm_isRightInvariant`,
  `PaperLib.BolAlgebra.phiBilinForm_isMulAssociative_iff`, `PaperLib.BolAlgebra.phiPderMap`,
  `PaperLib.BolAlgebra.pderSkewSubmodule`, `PaperLib.BolAlgebra.exact_pderSkew_phiPderMap`,
  `PaperLib.BolAlgebra.quotientPderSkewEquivRange`, `PaperLib.BolAlgebra.pderSkewSplitEquiv`
-/

public section

open _root_.LinearMap (BilinForm)

namespace PaperLib.BolAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Part 1: Pseudoderivations and Inner Pseudoderivations -/

section PseudoderivationsAndEnveloping

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- A *pseudoderivation* of `(mul, tri)` is a pair `(D, χ)` where `D : End_R(T)` is a derivation
of `tri` and satisfies `D (mul x y) = mul (D x) y + mul x (D y) + tri x y χ - mul (mul x y) χ`. -/
@[ext] structure Pseudoderivation (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) where
  /-- Underlying `R`-linear endomorphism `D`. -/
  toLinearMap : Module.End R T
  /-- Companion element `χ : T`. -/
  companion : T
  /-- Pseudoderivation law for `mul`. -/
  map_mul' : ∀ x y : T, toLinearMap (mul x y) =
    mul (toLinearMap x) y + mul x (toLinearMap y) + tri x y companion - mul (mul x y) companion
  /-- Derivation law for `tri`. -/
  map_tri' : ∀ x y z : T, toLinearMap (tri x y z) =
    tri (toLinearMap x) y z + tri x (toLinearMap y) z + tri x y (toLinearMap z)

namespace Pseudoderivation

variable {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}

instance : CoeFun (Pseudoderivation mul tri) (fun _ ↦ T → T) := ⟨fun P x ↦ P.toLinearMap x⟩

@[simp] theorem coe_apply (P : Pseudoderivation mul tri) (x : T) : P x = P.toLinearMap x := rfl

theorem map_mul (P : Pseudoderivation mul tri) (x y : T) :
    P.toLinearMap (mul x y) =
      mul (P.toLinearMap x) y + mul x (P.toLinearMap y) + tri x y P.companion -
        mul (mul x y) P.companion := P.map_mul' x y

theorem map_tri (P : Pseudoderivation mul tri) (x y z : T) :
    P.toLinearMap (tri x y z) =
      tri (P.toLinearMap x) y z + tri x (P.toLinearMap y) z + tri x y (P.toLinearMap z) :=
  P.map_tri' x y z

instance : Zero (Pseudoderivation mul tri) :=
  ⟨⟨0, 0, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩⟩

instance : Inhabited (Pseudoderivation mul tri) := ⟨0⟩

instance : Add (Pseudoderivation mul tri) :=
  ⟨fun P₁ P₂ ↦ ⟨P₁.toLinearMap + P₂.toLinearMap, P₁.companion + P₂.companion,
    fun x y ↦ by simp only [_root_.LinearMap.add_apply, map_add, P₁.map_mul, P₂.map_mul]; abel,
    fun x y z ↦ by simp only [_root_.LinearMap.add_apply, map_add, P₁.map_tri, P₂.map_tri]; abel⟩⟩

instance : Neg (Pseudoderivation mul tri) :=
  ⟨fun P ↦ ⟨-P.toLinearMap, -P.companion,
    fun x y ↦ by simp only [_root_.LinearMap.neg_apply, map_neg, P.map_mul]; abel,
    fun x y z ↦ by simp only [_root_.LinearMap.neg_apply, map_neg, P.map_tri]; abel⟩⟩

instance : Sub (Pseudoderivation mul tri) :=
  ⟨fun P₁ P₂ ↦ ⟨P₁.toLinearMap - P₂.toLinearMap, P₁.companion - P₂.companion,
    fun x y ↦ by simp only [_root_.LinearMap.sub_apply, map_sub, P₁.map_mul, P₂.map_mul]; abel,
    fun x y z ↦ by simp only [_root_.LinearMap.sub_apply, map_sub, P₁.map_tri, P₂.map_tri]; abel⟩⟩

instance : SMul ℕ (Pseudoderivation mul tri) :=
  ⟨fun n P ↦ ⟨n • P.toLinearMap, n • P.companion,
    fun x y ↦ by simp only [_root_.LinearMap.smul_apply, map_nsmul, P.map_mul, nsmul_add,
      nsmul_sub],
    fun x y z ↦ by simp only [_root_.LinearMap.smul_apply, map_nsmul, P.map_tri, nsmul_add]⟩⟩

instance : SMul ℤ (Pseudoderivation mul tri) :=
  ⟨fun n P ↦ ⟨n • P.toLinearMap, n • P.companion,
    fun x y ↦ by simp only [_root_.LinearMap.smul_apply, map_zsmul, P.map_mul, zsmul_add,
      zsmul_sub],
    fun x y z ↦ by simp only [_root_.LinearMap.smul_apply, map_zsmul, P.map_tri, zsmul_add]⟩⟩

instance : SMul R (Pseudoderivation mul tri) :=
  ⟨fun r P ↦ ⟨r • P.toLinearMap, r • P.companion,
    fun x y ↦ by simp only [_root_.LinearMap.smul_apply, map_smul, P.map_mul, smul_add, smul_sub],
    fun x y z ↦ by simp only [_root_.LinearMap.smul_apply, map_smul, P.map_tri, smul_add]⟩⟩

instance instAddCommGroup : AddCommGroup (Pseudoderivation mul tri) :=
  Function.Injective.addCommGroup
    (fun P : Pseudoderivation mul tri ↦ (P.toLinearMap, P.companion))
    (fun _ _ h ↦ Pseudoderivation.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (Pseudoderivation mul tri) :=
  Function.Injective.module R
    ⟨⟨fun P : Pseudoderivation mul tri ↦ (P.toLinearMap, P.companion), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ Pseudoderivation.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun _ _ ↦ rfl)

@[simp, grind =] theorem zero_toLinearMap : (0 : Pseudoderivation mul tri).toLinearMap = 0 := rfl

@[simp, grind =] theorem zero_companion : (0 : Pseudoderivation mul tri).companion = 0 := rfl

@[simp, grind =] theorem add_toLinearMap (a b : Pseudoderivation mul tri) :
    (a + b).toLinearMap = a.toLinearMap + b.toLinearMap := rfl

@[simp, grind =] theorem add_companion (a b : Pseudoderivation mul tri) :
    (a + b).companion = a.companion + b.companion := rfl

@[simp, grind =] theorem neg_toLinearMap (a : Pseudoderivation mul tri) :
    (-a).toLinearMap = -a.toLinearMap := rfl

@[simp, grind =] theorem neg_companion (a : Pseudoderivation mul tri) :
    (-a).companion = -a.companion := rfl

@[simp, grind =] theorem sub_toLinearMap (a b : Pseudoderivation mul tri) :
    (a - b).toLinearMap = a.toLinearMap - b.toLinearMap := rfl

@[simp, grind =] theorem sub_companion (a b : Pseudoderivation mul tri) :
    (a - b).companion = a.companion - b.companion := rfl

@[simp, grind =] theorem smul_toLinearMap (r : R) (a : Pseudoderivation mul tri) :
    (r • a).toLinearMap = r • a.toLinearMap := rfl

@[simp, grind =] theorem smul_companion (r : R) (a : Pseudoderivation mul tri) :
    (r • a).companion = r • a.companion := rfl

section LieStructure

variable (mul) (tri) [hL : PaperLib.LinearMap.IsLeftBol mul tri]

/-- Lie bracket `[(D₁, χ₁), (D₂, χ₂)] = ([D₁, D₂] + L(χ₁, χ₂), D₁ χ₂ - D₂ χ₁)` on
pseudoderivations of a left Bol algebra. -/
instance instBracket : Bracket (Pseudoderivation mul tri) (Pseudoderivation mul tri) where
  bracket P₁ P₂ :=
    { toLinearMap := ⁅P₁.toLinearMap, P₂.toLinearMap⁆ +
        PaperLib.LinearMap.ltsLeftMul tri P₁.companion P₂.companion
      companion := P₁.toLinearMap P₂.companion - P₂.toLinearMap P₁.companion
      map_mul' := fun x y ↦ by
        have hbr : ∀ (A B : Module.End R T) (w : T), ⁅A, B⁆ w = A (B w) - B (A w) :=
          fun _ _ _ ↦ rfl
        simp only [_root_.LinearMap.add_apply, PaperLib.LinearMap.ltsLeftMul_apply, hbr,
          _root_.LinearMap.sub_apply, map_sub, P₁.map_mul, P₂.map_mul, map_add, P₁.map_tri,
          P₂.map_tri, hL.bol_id P₁.companion P₂.companion x y]
        have hex : tri x y (mul P₁.companion P₂.companion) -
              mul (mul x y) (mul P₁.companion P₂.companion) -
              mul (tri x y P₁.companion) P₂.companion +
              mul (tri x y P₂.companion) P₁.companion +
              tri (mul x y) P₁.companion P₂.companion -
              tri (mul x y) P₂.companion P₁.companion = 0 := by
          rw [hL.bol_id x y P₁.companion P₂.companion,
            hL.mul_skew P₁.companion (tri x y P₂.companion),
            hL.mul_skew (mul P₁.companion P₂.companion) (mul x y)]
          have hc := hL.tri_cycle P₁.companion P₂.companion (mul x y)
          rw [hL.tri_skew_left (mul x y) P₂.companion P₁.companion] at hc
          have hcy : tri P₁.companion P₂.companion (mul x y) =
              tri (mul x y) P₂.companion P₁.companion - tri (mul x y) P₁.companion P₂.companion :=
            sub_eq_zero.mp (by rw [← hc]; abel)
          rw [hcy]
          abel
        rw [← sub_eq_zero, ← hex]
        abel
      map_tri' := fun x y z ↦ by
        have hbr : ∀ (A B : Module.End R T) (w : T), ⁅A, B⁆ w = A (B w) - B (A w) :=
          fun _ _ _ ↦ rfl
        simp only [_root_.LinearMap.add_apply, _root_.LinearMap.sub_apply,
          PaperLib.LinearMap.ltsLeftMul_apply, hbr, map_sub, map_add, P₁.map_tri, P₂.map_tri,
          hL.tri_deriv P₁.companion P₂.companion x y z]
        abel }

@[simp, grind =] theorem lie_toLinearMap (P₁ P₂ : Pseudoderivation mul tri) :
    ⁅P₁, P₂⁆.toLinearMap =
      ⁅P₁.toLinearMap, P₂.toLinearMap⁆ +
        PaperLib.LinearMap.ltsLeftMul tri P₁.companion P₂.companion := rfl

@[simp, grind =] theorem lie_companion (P₁ P₂ : Pseudoderivation mul tri) :
    ⁅P₁, P₂⁆.companion = P₁.toLinearMap P₂.companion - P₂.toLinearMap P₁.companion := rfl

/-- `LieRing` instance on `Pseudoderivation mul tri`. -/
instance instLieRing : LieRing (Pseudoderivation mul tri) where
  add_lie a b c := by
    refine Pseudoderivation.ext ?_ ?_
    · simp [add_lie, map_add]; abel
    · simp [map_add]; abel
  lie_add a b c := by
    refine Pseudoderivation.ext ?_ ?_
    · simp [lie_add, map_add]; abel
    · simp [map_add]; abel
  lie_self a := by
    refine Pseudoderivation.ext ?_ ?_
    · simp only [lie_toLinearMap, lie_self, zero_add, zero_toLinearMap]
      ext w; exact hL.tri_self_left a.companion w
    · simp
  leibniz_lie a b c := by
    let f : Pseudoderivation mul tri →
        PaperLib.LinearMap.LTSDerivEnvelopingLie tri hL.toIsLieTripleSystem :=
      fun P ↦ ⟨-P.companion, ⟨P.toLinearMap, P.map_tri'⟩⟩
    have finj : Function.Injective f := fun P₁ P₂ h ↦ Pseudoderivation.ext
      (congrArg (fun x ↦ x.deriv.1) h)
      (neg_inj.mp (congrArg PaperLib.LinearMap.LTSDerivEnvelopingLie.vec h))
    have flie : ∀ P₁ P₂ : Pseudoderivation mul tri, f ⁅P₁, P₂⁆ = ⁅f P₁, f P₂⁆ := fun P₁ P₂ ↦ by
      refine PaperLib.LinearMap.LTSDerivEnvelopingLie.ext ?_ (Subtype.ext ?_)
      · simp only [f, PaperLib.LinearMap.LTSDerivEnvelopingLie.lie_vec, lie_companion, map_neg,
          neg_sub]
        abel
      · change ⁅P₁.toLinearMap, P₂.toLinearMap⁆ +
            PaperLib.LinearMap.ltsLeftMul tri P₁.companion P₂.companion =
          ⁅P₁.toLinearMap, P₂.toLinearMap⁆ +
            PaperLib.LinearMap.ltsLeftMul tri (-P₁.companion) (-P₂.companion)
        simp only [map_neg, _root_.LinearMap.neg_apply, neg_neg]
    have fadd : ∀ P₁ P₂ : Pseudoderivation mul tri, f (P₁ + P₂) = f P₁ + f P₂ := fun _ _ ↦
      PaperLib.LinearMap.LTSDerivEnvelopingLie.ext (by simp [f]; abel) (Subtype.ext rfl)
    exact finj (by simp only [flie, fadd]; exact leibniz_lie (f a) (f b) (f c))

/-- `LieAlgebra R` instance on `Pseudoderivation mul tri`. -/
instance instLieAlgebra : LieAlgebra R (Pseudoderivation mul tri) where
  lie_smul r a b := by
    refine Pseudoderivation.ext ?_ ?_
    · simp [lie_smul, smul_add]
    · simp [smul_sub]

end LieStructure

end Pseudoderivation

section InnerAndSubalgebras

open TensorProduct

variable (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)

/-- Inner pseudoderivation `(L(u, v), mul u v)` of a left Bol algebra. -/
@[expose] def innerPseudoderivation [hL : PaperLib.LinearMap.IsLeftBol mul tri] (u v : T) :
    Pseudoderivation mul tri where
  toLinearMap := PaperLib.LinearMap.ltsLeftMul tri u v
  companion := mul u v
  map_mul' := hL.bol_id u v
  map_tri' := hL.tri_deriv u v

theorem innerPseudoderivation_def [PaperLib.LinearMap.IsLeftBol mul tri] (u v : T) :
    (innerPseudoderivation mul tri u v).toLinearMap = PaperLib.LinearMap.ltsLeftMul tri u v ∧
      (innerPseudoderivation mul tri u v).companion = mul u v := ⟨rfl, rfl⟩

@[simp, grind =] theorem innerPseudoderivation_toLinearMap [PaperLib.LinearMap.IsLeftBol mul tri]
    (u v : T) :
    (innerPseudoderivation mul tri u v).toLinearMap = PaperLib.LinearMap.ltsLeftMul tri u v := rfl

@[simp, grind =] theorem innerPseudoderivation_companion [PaperLib.LinearMap.IsLeftBol mul tri]
    (u v : T) :
    (innerPseudoderivation mul tri u v).companion = mul u v := rfl

/-- Canonical `R`-linear map `T ⊗[R] T →ₗ[R] Pseudoderivation mul tri` sending `u ⊗ₜ v` to
`innerPseudoderivation mul tri u v`. -/
@[expose] def innerTensorMap [PaperLib.LinearMap.IsLeftBol mul tri] :
    T ⊗[R] T →ₗ[R] Pseudoderivation mul tri :=
  TensorProduct.lift (_root_.LinearMap.mk₂ R (innerPseudoderivation mul tri)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp)
    (fun _ _ _ ↦ by ext <;> simp) (fun _ _ _ ↦ by ext <;> simp))

@[simp, grind =] theorem innerTensorMap_tmul [PaperLib.LinearMap.IsLeftBol mul tri] (u v : T) :
    innerTensorMap mul tri (u ⊗ₜ[R] v) = innerPseudoderivation mul tri u v := rfl

@[simp, grind =] theorem innerTensorMap_toLinearMap [PaperLib.LinearMap.IsLeftBol mul tri]
    (t : T ⊗[R] T) :
    (innerTensorMap mul tri t).toLinearMap = PaperLib.LinearMap.ltsTensorMap tri t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp
  | add x y hx hy => simp [hx, hy]

/-- The `LieIdeal` of inner pseudoderivations spanned by `{innerPseudoderivation mul tri u v}`. -/
@[expose] def innerSubmodule [hL : PaperLib.LinearMap.IsLeftBol mul tri] :
    LieIdeal R (Pseudoderivation mul tri) :=
  { Submodule.span R (Set.range fun p : T × T ↦ innerPseudoderivation mul tri p.1 p.2) with
    lie_mem := by
      intro P Q hQ
      change Q ∈ Submodule.span R (Set.range fun p : T × T ↦ innerPseudoderivation mul tri p.1 p.2)
        at hQ
      change ⁅P, Q⁆ ∈
        Submodule.span R (Set.range fun p : T × T ↦ innerPseudoderivation mul tri p.1 p.2)
      induction hQ using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨⟨u, v⟩, rfl⟩
        have hbr : ⁅P, innerPseudoderivation mul tri u v⁆ =
            innerPseudoderivation mul tri (P u) v + innerPseudoderivation mul tri u (P v) +
              innerPseudoderivation mul tri P.companion (mul u v) := by
          ext
          · simp [PaperLib.LinearMap.mem_ltsDerivSubalgebra_bracket_ltsLeftMul P.map_tri' u v]
          · simp only [Pseudoderivation.lie_companion, innerPseudoderivation_companion,
              innerPseudoderivation_toLinearMap, PaperLib.LinearMap.ltsLeftMul_apply,
              Pseudoderivation.add_companion]
            rw [P.map_mul u v, hL.mul_skew (mul u v) P.companion]; abel
        rw [hbr]
        exact add_mem (add_mem (Submodule.subset_span ⟨(P u, v), rfl⟩)
          (Submodule.subset_span ⟨(u, P v), rfl⟩))
          (Submodule.subset_span ⟨(P.companion, mul u v), rfl⟩)
      | zero => simp
      | add _ _ _ _ hx hy => rw [lie_add]; exact add_mem hx hy
      | smul r _ _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx }

theorem mem_innerSubmodule_iff [PaperLib.LinearMap.IsLeftBol mul tri]
    {P : Pseudoderivation mul tri} :
    P ∈ innerSubmodule mul tri ↔
      P ∈ Submodule.span R (Set.range fun p : T × T ↦ innerPseudoderivation mul tri p.1 p.2) :=
  Iff.rfl

theorem innerPseudoderivation_mem_innerSubmodule [PaperLib.LinearMap.IsLeftBol mul tri] (u v : T) :
    innerPseudoderivation mul tri u v ∈ innerSubmodule mul tri :=
  Submodule.subset_span ⟨(u, v), rfl⟩

theorem innerTensorMap_mem_innerSubmodule [PaperLib.LinearMap.IsLeftBol mul tri] (t : T ⊗[R] T) :
    innerTensorMap mul tri t ∈ innerSubmodule mul tri := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => simp [innerPseudoderivation_mem_innerSubmodule]
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- Every inner pseudoderivation has linear part in `PaperLib.LinearMap.ltsInnerSubalgebra`. -/
theorem toLinearMap_mem_ltsInnerSubalgebra_of_mem_innerSubmodule
    [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    {P : Pseudoderivation mul tri} (hP : P ∈ innerSubmodule mul tri) :
    P.toLinearMap ∈ PaperLib.LinearMap.ltsInnerSubalgebra tri hL.toIsLieTripleSystem := by
  rw [mem_innerSubmodule_iff] at hP
  induction hP using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨⟨u, v⟩, rfl⟩
    exact PaperLib.LinearMap.ltsLeftMul_mem_ltsInnerSubalgebra tri hL.toIsLieTripleSystem u v
  | zero => simp
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul r _ _ hx => exact Submodule.smul_mem _ r hx

/-- The Lie subalgebra `pderSubalgebra mul tri` of `Module.End R T` consisting of linear parts of
pseudoderivations. -/
@[expose] def pderSubalgebra [hL : PaperLib.LinearMap.IsLeftBol mul tri] :
    LieSubalgebra R (Module.End R T) where
  carrier := { D : Module.End R T | ∃ P : Pseudoderivation mul tri, P.toLinearMap = D }
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by rintro _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩; exact ⟨P₁ + P₂, rfl⟩
  smul_mem' := by rintro r _ ⟨P, rfl⟩; exact ⟨r • P, rfl⟩
  lie_mem' := by
    rintro _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩
    refine ⟨⁅P₁, P₂⁆ - innerPseudoderivation mul tri P₁.companion P₂.companion, ?_⟩
    simp

theorem mem_pderSubalgebra_iff [PaperLib.LinearMap.IsLeftBol mul tri] {D : Module.End R T} :
    D ∈ pderSubalgebra mul tri ↔ ∃ P : Pseudoderivation mul tri, P.toLinearMap = D := Iff.rfl

/-- Every endomorphism in `pderSubalgebra mul tri` is a derivation of `tri`. -/
theorem pderSubalgebra_le_ltsDerivSubalgebra [hL : PaperLib.LinearMap.IsLeftBol mul tri] :
    pderSubalgebra mul tri ≤
      PaperLib.LinearMap.ltsDerivSubalgebra tri hL.toIsLieTripleSystem := by
  rintro D ⟨P, rfl⟩
  exact P.map_tri'

/-! ### Part 2: Mikheev and Standard Enveloping Lie Algebras -/

/-- **Mikheev enveloping Lie algebra** `T ⊕ Pder(T)` of a Bol algebra. -/
@[ext] structure BolEnvelopingLie where
  /-- Vector part in `T`. -/
  vec : T
  /-- Pseudoderivation part in `Pseudoderivation mul tri`. -/
  pder : Pseudoderivation mul tri

namespace BolEnvelopingLie

variable {mul tri}

instance : Zero (BolEnvelopingLie mul tri) := ⟨⟨0, 0⟩⟩

instance : Inhabited (BolEnvelopingLie mul tri) := ⟨0⟩

instance : Add (BolEnvelopingLie mul tri) := ⟨fun a b ↦ ⟨a.vec + b.vec, a.pder + b.pder⟩⟩

instance : Neg (BolEnvelopingLie mul tri) := ⟨fun a ↦ ⟨-a.vec, -a.pder⟩⟩

instance : Sub (BolEnvelopingLie mul tri) := ⟨fun a b ↦ ⟨a.vec - b.vec, a.pder - b.pder⟩⟩

instance : SMul ℕ (BolEnvelopingLie mul tri) := ⟨fun n a ↦ ⟨n • a.vec, n • a.pder⟩⟩

instance : SMul ℤ (BolEnvelopingLie mul tri) := ⟨fun n a ↦ ⟨n • a.vec, n • a.pder⟩⟩

instance : SMul R (BolEnvelopingLie mul tri) := ⟨fun r a ↦ ⟨r • a.vec, r • a.pder⟩⟩

instance instAddCommGroup : AddCommGroup (BolEnvelopingLie mul tri) :=
  Function.Injective.addCommGroup
    (fun a : BolEnvelopingLie mul tri ↦ (a.vec, a.pder))
    (fun _ _ h ↦ BolEnvelopingLie.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module R (BolEnvelopingLie mul tri) :=
  Function.Injective.module R
    ⟨⟨fun a : BolEnvelopingLie mul tri ↦ (a.vec, a.pder), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ BolEnvelopingLie.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun _ _ ↦ rfl)

@[simp, grind =] theorem zero_vec : (0 : BolEnvelopingLie mul tri).vec = 0 := rfl

@[simp, grind =] theorem zero_pder : (0 : BolEnvelopingLie mul tri).pder = 0 := rfl

@[simp, grind =] theorem add_vec (a b : BolEnvelopingLie mul tri) :
    (a + b).vec = a.vec + b.vec := rfl

@[simp, grind =] theorem add_pder (a b : BolEnvelopingLie mul tri) :
    (a + b).pder = a.pder + b.pder := rfl

@[simp, grind =] theorem neg_vec (a : BolEnvelopingLie mul tri) : (-a).vec = -a.vec := rfl

@[simp, grind =] theorem neg_pder (a : BolEnvelopingLie mul tri) : (-a).pder = -a.pder := rfl

@[simp, grind =] theorem sub_vec (a b : BolEnvelopingLie mul tri) :
    (a - b).vec = a.vec - b.vec := rfl

@[simp, grind =] theorem sub_pder (a b : BolEnvelopingLie mul tri) :
    (a - b).pder = a.pder - b.pder := rfl

@[simp, grind =] theorem smul_vec (r : R) (a : BolEnvelopingLie mul tri) :
    (r • a).vec = r • a.vec := rfl

@[simp, grind =] theorem smul_pder (r : R) (a : BolEnvelopingLie mul tri) :
    (r • a).pder = r • a.pder := rfl

section LieStructure

variable (mul) (tri) [hL : PaperLib.LinearMap.IsLeftBol mul tri]

/-- Lie bracket on `BolEnvelopingLie mul tri`:
`[(x₁, Π₁, χ₁), (x₂, Π₂, χ₂)] = (x₁*x₂ + Π₁ x₂ - Π₂ x₁ - χ₁*x₂ + χ₂*x₁,
[Π₁, Π₂] + L(x₁ - χ₁, x₂ - χ₂), Π₁ χ₂ - Π₂ χ₁ + x₁*x₂ - χ₁*x₂ + χ₂*x₁)`. -/
instance instBracket : Bracket (BolEnvelopingLie mul tri) (BolEnvelopingLie mul tri) where
  bracket a b :=
    { vec := mul a.vec b.vec + a.pder b.vec - b.pder a.vec -
        mul a.pder.companion b.vec + mul b.pder.companion a.vec
      pder := ⁅a.pder, b.pder⁆ + innerPseudoderivation mul tri a.vec b.vec -
        innerPseudoderivation mul tri a.pder.companion b.vec +
        innerPseudoderivation mul tri b.pder.companion a.vec }

@[simp, grind =] theorem lie_vec (a b : BolEnvelopingLie mul tri) :
    ⁅a, b⁆.vec = mul a.vec b.vec + a.pder b.vec - b.pder a.vec -
      mul a.pder.companion b.vec + mul b.pder.companion a.vec := rfl

@[simp, grind =] theorem lie_pder (a b : BolEnvelopingLie mul tri) :
    ⁅a, b⁆.pder = ⁅a.pder, b.pder⁆ + innerPseudoderivation mul tri a.vec b.vec -
      innerPseudoderivation mul tri a.pder.companion b.vec +
      innerPseudoderivation mul tri b.pder.companion a.vec := rfl

/-- Underlying `R`-linear map `(x, Π, χ) ↦ (x - χ, Π)` into `LTSDerivEnvelopingLie`. -/
@[expose] def toLTSDerivLinear :
    BolEnvelopingLie mul tri →ₗ[R]
      PaperLib.LinearMap.LTSDerivEnvelopingLie tri hL.toIsLieTripleSystem where
  toFun g := ⟨g.vec - g.pder.companion, ⟨g.pder.toLinearMap, g.pder.map_tri'⟩⟩
  map_add' _ _ := PaperLib.LinearMap.LTSDerivEnvelopingLie.ext
    (by simp [sub_add_sub_comm]) (Subtype.ext rfl)
  map_smul' _ _ :=
    PaperLib.LinearMap.LTSDerivEnvelopingLie.ext (by simp [smul_sub]) (Subtype.ext rfl)

@[simp] theorem toLTSDerivLinear_vec (g : BolEnvelopingLie mul tri) :
    (toLTSDerivLinear mul tri g).vec = g.vec - g.pder.companion := rfl

@[simp] theorem toLTSDerivLinear_deriv (g : BolEnvelopingLie mul tri) :
    ((toLTSDerivLinear mul tri g).deriv : Module.End R T) = g.pder.toLinearMap := rfl

/-- Compatibility of `toLTSDerivLinear` with the Lie brackets on `BolEnvelopingLie` and
`LTSDerivEnvelopingLie`. -/
theorem toLTSDerivLinear_lie (a b : BolEnvelopingLie mul tri) :
    toLTSDerivLinear mul tri ⁅a, b⁆ =
      ⁅toLTSDerivLinear mul tri a, toLTSDerivLinear mul tri b⁆ := by
  refine PaperLib.LinearMap.LTSDerivEnvelopingLie.ext ?_ (Subtype.ext ?_)
  · simp [map_sub]; abel
  · change ⁅a.pder.toLinearMap, b.pder.toLinearMap⁆ +
        PaperLib.LinearMap.ltsLeftMul tri a.pder.companion b.pder.companion +
        PaperLib.LinearMap.ltsLeftMul tri a.vec b.vec -
        PaperLib.LinearMap.ltsLeftMul tri a.pder.companion b.vec +
        PaperLib.LinearMap.ltsLeftMul tri b.pder.companion a.vec =
      ⁅a.pder.toLinearMap, b.pder.toLinearMap⁆ +
        PaperLib.LinearMap.ltsLeftMul tri (a.vec - a.pder.companion) (b.vec - b.pder.companion)
    have hsk : ∀ u v : T,
        PaperLib.LinearMap.ltsLeftMul tri u v = -PaperLib.LinearMap.ltsLeftMul tri v u :=
      fun u v ↦ by ext w; exact hL.tri_skew_left v u w
    simp only [map_sub, _root_.LinearMap.sub_apply]
    rw [hsk a.vec b.pder.companion]; abel

/-- Expansion of the companion part `⁅a, b⁆.pder.companion` in `BolEnvelopingLie`. -/
theorem lie_companion_eq (a b : BolEnvelopingLie mul tri) :
    ⁅a, b⁆.pder.companion =
      a.pder.toLinearMap b.pder.companion - b.pder.toLinearMap a.pder.companion +
        mul (a.vec - a.pder.companion) (b.vec - b.pder.companion) -
        mul a.pder.companion b.pder.companion := by
  simp only [lie_pder, Pseudoderivation.add_companion, Pseudoderivation.sub_companion,
    Pseudoderivation.lie_companion, innerPseudoderivation_companion, map_sub,
    _root_.LinearMap.sub_apply]
  rw [hL.mul_skew a.vec b.pder.companion]; abel

/-- Vanishing of the companion Jacobiator in `BolEnvelopingLie mul tri`. -/
theorem lie_cyclicSum_companion_eq_zero (a b c : BolEnvelopingLie mul tri) :
    (⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆).pder.companion = 0 := by
  have hcomp : ∀ g₁ g₂ g₃ : BolEnvelopingLie mul tri,
      ⁅g₁, ⁅g₂, g₃⁆⁆.pder.companion =
        g₁.pder.toLinearMap (g₂.pder.toLinearMap g₃.pder.companion -
          g₃.pder.toLinearMap g₂.pder.companion +
          mul (g₂.vec - g₂.pder.companion) (g₃.vec - g₃.pder.companion) -
          mul g₂.pder.companion g₃.pder.companion) -
        (⁅g₂.pder.toLinearMap, g₃.pder.toLinearMap⁆ +
          PaperLib.LinearMap.ltsLeftMul tri (g₂.vec - g₂.pder.companion)
            (g₃.vec - g₃.pder.companion))
          g₁.pder.companion +
        mul (g₁.vec - g₁.pder.companion)
          (g₂.pder.toLinearMap (g₃.vec - g₃.pder.companion) -
            g₃.pder.toLinearMap (g₂.vec - g₂.pder.companion)) -
        mul g₁.pder.companion (g₂.pder.toLinearMap g₃.pder.companion -
          g₃.pder.toLinearMap g₂.pder.companion +
          mul (g₂.vec - g₂.pder.companion) (g₃.vec - g₃.pder.companion) -
          mul g₂.pder.companion g₃.pder.companion) := by
    intro g₁ g₂ g₃
    have hv : ⁅g₂, g₃⁆.vec - ⁅g₂, g₃⁆.pder.companion =
        g₂.pder.toLinearMap (g₃.vec - g₃.pder.companion) -
          g₃.pder.toLinearMap (g₂.vec - g₂.pder.companion) := by
      simpa using congrArg PaperLib.LinearMap.LTSDerivEnvelopingLie.vec
        (toLTSDerivLinear_lie mul tri g₂ g₃)
    have hv' : ⁅g₂, g₃⁆.vec - (g₂.pder.toLinearMap g₃.pder.companion -
          g₃.pder.toLinearMap g₂.pder.companion +
          mul (g₂.vec - g₂.pder.companion) (g₃.vec - g₃.pder.companion) -
          mul g₂.pder.companion g₃.pder.companion) =
        g₂.pder.toLinearMap (g₃.vec - g₃.pder.companion) -
          g₃.pder.toLinearMap (g₂.vec - g₂.pder.companion) := by
      rwa [← lie_companion_eq mul tri g₂ g₃]
    have hd : ⁅g₂, g₃⁆.pder.toLinearMap =
        ⁅g₂.pder.toLinearMap, g₃.pder.toLinearMap⁆ +
          PaperLib.LinearMap.ltsLeftMul tri (g₂.vec - g₂.pder.companion)
            (g₃.vec - g₃.pder.companion) := by
      simpa using congrArg (fun x ↦ x.deriv.1) (toLTSDerivLinear_lie mul tri g₂ g₃)
    rw [lie_companion_eq mul tri g₁ ⁅g₂, g₃⁆, lie_companion_eq mul tri g₂ g₃, hv', hd]
  have h1 := hcomp a b c; have h2 := hcomp b c a; have h3 := hcomp c a b
  have hbr : ∀ (A B : Module.End R T) (w : T), ⁅A, B⁆ w = A (B w) - B (A w) := fun _ _ _ ↦ rfl
  have hterm : ∀ g₁ g₂ g₃ : BolEnvelopingLie mul tri,
      g₁.pder.toLinearMap (mul (g₂.vec - g₂.pder.companion) (g₃.vec - g₃.pder.companion) -
          mul g₂.pder.companion g₃.pder.companion) -
        PaperLib.LinearMap.ltsLeftMul tri (g₂.vec - g₂.pder.companion) (g₃.vec - g₃.pder.companion)
          g₁.pder.companion -
        mul g₁.pder.companion (mul (g₂.vec - g₂.pder.companion) (g₃.vec - g₃.pder.companion) -
          mul g₂.pder.companion g₃.pder.companion) =
        mul (g₁.pder.toLinearMap (g₂.vec - g₂.pder.companion)) (g₃.vec - g₃.pder.companion) +
        mul (g₂.vec - g₂.pder.companion) (g₁.pder.toLinearMap (g₃.vec - g₃.pder.companion)) -
        mul (g₁.pder.toLinearMap g₂.pder.companion) g₃.pder.companion -
        mul g₂.pder.companion (g₁.pder.toLinearMap g₃.pder.companion) -
        tri g₂.pder.companion g₃.pder.companion g₁.pder.companion := by
    intro g₁ g₂ g₃
    rw [map_sub g₁.pder.toLinearMap, g₁.pder.map_mul, g₁.pder.map_mul]
    simp only [PaperLib.LinearMap.ltsLeftMul_apply]
    rw [hL.mul_skew (mul (g₂.vec - g₂.pder.companion) (g₃.vec - g₃.pder.companion))
        g₁.pder.companion,
      hL.mul_skew (mul g₂.pder.companion g₃.pder.companion) g₁.pder.companion]
    rw [map_sub (mul g₁.pder.companion)]
    abel
  simp only [add_pder, Pseudoderivation.add_companion]
  rw [h1, h2, h3]
  have hf : ∀ p q r : BolEnvelopingLie mul tri,
      p.pder.toLinearMap (q.pder.toLinearMap r.pder.companion -
          r.pder.toLinearMap q.pder.companion +
          mul (q.vec - q.pder.companion) (r.vec - r.pder.companion) -
          mul q.pder.companion r.pder.companion) -
        (⁅q.pder.toLinearMap, r.pder.toLinearMap⁆ +
          PaperLib.LinearMap.ltsLeftMul tri (q.vec - q.pder.companion) (r.vec - r.pder.companion))
          p.pder.companion +
        mul (p.vec - p.pder.companion)
          (q.pder.toLinearMap (r.vec - r.pder.companion) -
            r.pder.toLinearMap (q.vec - q.pder.companion)) -
        mul p.pder.companion (q.pder.toLinearMap r.pder.companion -
          r.pder.toLinearMap q.pder.companion +
          mul (q.vec - q.pder.companion) (r.vec - r.pder.companion) -
          mul q.pder.companion r.pder.companion) =
      (p.pder.toLinearMap (q.pder.toLinearMap r.pder.companion) -
        p.pder.toLinearMap (r.pder.toLinearMap q.pder.companion) -
        q.pder.toLinearMap (r.pder.toLinearMap p.pder.companion) +
        r.pder.toLinearMap (q.pder.toLinearMap p.pder.companion)) +
      (mul (p.vec - p.pder.companion) (q.pder.toLinearMap (r.vec - r.pder.companion)) -
        mul (p.vec - p.pder.companion) (r.pder.toLinearMap (q.vec - q.pder.companion))) -
      (mul p.pder.companion (q.pder.toLinearMap r.pder.companion) -
        mul p.pder.companion (r.pder.toLinearMap q.pder.companion)) +
      (p.pder.toLinearMap (mul (q.vec - q.pder.companion) (r.vec - r.pder.companion) -
          mul q.pder.companion r.pder.companion) -
        PaperLib.LinearMap.ltsLeftMul tri (q.vec - q.pder.companion) (r.vec - r.pder.companion)
          p.pder.companion -
        mul p.pder.companion (mul (q.vec - q.pder.companion) (r.vec - r.pder.companion) -
          mul q.pder.companion r.pder.companion)) := by
    intro p q r
    simp only [_root_.LinearMap.add_apply, hbr]
    rw [map_sub p.pder.toLinearMap, map_add p.pder.toLinearMap, map_sub p.pder.toLinearMap,
      map_sub p.pder.toLinearMap]
    rw [map_sub (mul (p.vec - p.pder.companion))]
    rw [map_sub (mul p.pder.companion), map_add (mul p.pder.companion),
      map_sub (mul p.pder.companion), map_sub (mul p.pder.companion)]
    abel
  rw [hf a b c, hf b c a, hf c a b, hterm a b c, hterm b c a, hterm c a b,
    hL.mul_skew (a.vec - a.pder.companion) (b.pder.toLinearMap (c.vec - c.pder.companion)),
    hL.mul_skew (b.vec - b.pder.companion) (c.pder.toLinearMap (a.vec - a.pder.companion)),
    hL.mul_skew (c.vec - c.pder.companion) (a.pder.toLinearMap (b.vec - b.pder.companion)),
    hL.mul_skew a.pder.companion (b.pder.toLinearMap c.pder.companion),
    hL.mul_skew b.pder.companion (c.pder.toLinearMap a.pder.companion),
    hL.mul_skew c.pder.companion (a.pder.toLinearMap b.pder.companion)]
  have hcyc := hL.tri_cycle b.pder.companion c.pder.companion a.pder.companion
  have hct : tri b.pder.companion c.pder.companion a.pder.companion =
      -tri c.pder.companion a.pder.companion b.pder.companion -
        tri a.pder.companion b.pder.companion c.pder.companion :=
    sub_eq_zero.mp (by rw [← hcyc]; abel)
  rw [hct]
  abel

/-- `LieRing` instance on `BolEnvelopingLie mul tri`. -/
instance instLieRing : LieRing (BolEnvelopingLie mul tri) where
  add_lie a b c := by
    refine BolEnvelopingLie.ext ?_ (Pseudoderivation.ext ?_ ?_) <;> simp [map_add] <;> abel
  lie_add a b c := by
    refine BolEnvelopingLie.ext ?_ (Pseudoderivation.ext ?_ ?_) <;> simp [map_add] <;> abel
  lie_self a := by
    refine BolEnvelopingLie.ext ?_ (Pseudoderivation.ext ?_ ?_)
    · simp [hL.mul_self]
    · simp only [lie_pder, Pseudoderivation.add_toLinearMap, Pseudoderivation.sub_toLinearMap,
        lie_self, innerPseudoderivation_toLinearMap, zero_pder, Pseudoderivation.zero_toLinearMap,
        zero_add]
      ext w
      simp [hL.tri_self_left a.vec w]
    · simp [hL.mul_self]
  leibniz_lie a b c := by
    have hsk : ∀ u v : BolEnvelopingLie mul tri, ⁅u, v⁆ = -⁅v, u⁆ := fun u v ↦ by
      refine BolEnvelopingLie.ext ?_ (Pseudoderivation.ext ?_ ?_)
      · simp [hL.mul_skew u.vec v.vec, hL.mul_skew u.pder.companion v.vec,
          hL.mul_skew v.pder.companion u.vec]; abel
      · simp only [neg_pder, Pseudoderivation.neg_toLinearMap, lie_pder,
          Pseudoderivation.add_toLinearMap, Pseudoderivation.sub_toLinearMap,
          Pseudoderivation.lie_toLinearMap, innerPseudoderivation_toLinearMap]
        rw [← lie_skew u.pder.toLinearMap v.pder.toLinearMap]
        have ht : ∀ p q : T,
            PaperLib.LinearMap.ltsLeftMul tri p q = -PaperLib.LinearMap.ltsLeftMul tri q p :=
          fun p q ↦ by ext w; exact hL.tri_skew_left q p w
        rw [ht u.vec v.vec, ht u.pder.companion v.vec, ht v.pder.companion u.vec,
          ht u.pder.companion v.pder.companion]; abel
      · simp [hL.mul_skew u.vec v.vec, hL.mul_skew u.pder.companion v.vec,
          hL.mul_skew v.pder.companion u.vec]; abel
    have hneg_br : ∀ x y : BolEnvelopingLie mul tri,
        ⁅-x, y⁆ = -⁅x, y⁆ ∧ ⁅x, -y⁆ = -⁅x, y⁆ := fun x y ↦ by
      refine ⟨BolEnvelopingLie.ext ?_ (Pseudoderivation.ext ?_ ?_),
        BolEnvelopingLie.ext ?_ (Pseudoderivation.ext ?_ ?_)⟩ <;>
        simp only [neg_vec, neg_pder, lie_vec, lie_pder, Pseudoderivation.neg_toLinearMap,
          Pseudoderivation.neg_companion, Pseudoderivation.add_toLinearMap,
          Pseudoderivation.sub_toLinearMap, Pseudoderivation.add_companion,
          Pseudoderivation.sub_companion, Pseudoderivation.lie_toLinearMap,
          Pseudoderivation.lie_companion, innerPseudoderivation_toLinearMap,
          innerPseudoderivation_companion, map_neg, _root_.LinearMap.neg_apply, neg_lie,
          lie_neg] <;>
        abel
    let J := ⁅a, ⁅b, c⁆⁆ - (⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆)
    have hJ : J = ⁅a, ⁅b, c⁆⁆ + ⁅b, ⁅c, a⁆⁆ + ⁅c, ⁅a, b⁆⁆ := by
      dsimp [J]
      have h1 : ⁅⁅a, b⁆, c⁆ = -⁅c, ⁅a, b⁆⁆ := hsk ⁅a, b⁆ c
      have h2 : ⁅b, ⁅a, c⁆⁆ = -⁅b, ⁅c, a⁆⁆ := by rw [hsk a c, (hneg_br b ⁅c, a⁆).2]
      rw [h1, h2]; abel
    have hD : toLTSDerivLinear mul tri J = 0 := by
      dsimp [J]
      simp only [map_sub, map_add, toLTSDerivLinear_lie]
      exact sub_eq_zero.mpr (leibniz_lie _ _ _)
    have hDc : J.pder.companion = 0 := by
      rw [hJ]; exact lie_cyclicSum_companion_eq_zero mul tri a b c
    have hDv : J.vec = 0 := sub_eq_zero.mp <| by
      simpa [hDc] using congrArg PaperLib.LinearMap.LTSDerivEnvelopingLie.vec hD
    have hDl : J.pder.toLinearMap = 0 := by
      simpa using congrArg (fun x ↦ x.deriv.1) hD
    have hJ0 : J = 0 := BolEnvelopingLie.ext hDv (Pseudoderivation.ext hDl hDc)
    exact sub_eq_zero.mp hJ0

/-- `LieAlgebra R` instance on `BolEnvelopingLie mul tri`. -/
instance instLieAlgebra : LieAlgebra R (BolEnvelopingLie mul tri) where
  lie_smul r a b := by
    refine BolEnvelopingLie.ext ?_ (Pseudoderivation.ext ?_ ?_) <;>
      simp [smul_add, smul_sub, lie_smul]

end LieStructure

end BolEnvelopingLie

/-- Canonical Lie homomorphism `BolEnvelopingLie mul tri →ₗ⁅R⁆ LTSDerivEnvelopingLie` sending
`(x, D, χ) ↦ (x - χ, D)`. -/
@[expose] def toLTSEnvelope [hL : PaperLib.LinearMap.IsLeftBol mul tri] :
    BolEnvelopingLie mul tri →ₗ⁅R⁆
      PaperLib.LinearMap.LTSDerivEnvelopingLie tri hL.toIsLieTripleSystem where
  __ := BolEnvelopingLie.toLTSDerivLinear mul tri
  map_lie' := BolEnvelopingLie.toLTSDerivLinear_lie mul tri _ _

@[simp, grind =] theorem toLTSEnvelope_vec [PaperLib.LinearMap.IsLeftBol mul tri]
    (g : BolEnvelopingLie mul tri) :
    (toLTSEnvelope mul tri g).vec = g.vec - g.pder.companion := rfl

@[simp, grind =] theorem toLTSEnvelope_deriv [PaperLib.LinearMap.IsLeftBol mul tri]
    (g : BolEnvelopingLie mul tri) :
    ((toLTSEnvelope mul tri g).deriv : Module.End R T) = g.pder.toLinearMap := rfl

/-- **Standard enveloping Lie algebra** of a left Bol algebra:
`{ g : BolEnvelopingLie mul tri | g.pder ∈ innerSubmodule mul tri }`. -/
@[expose] def standardEnvelopingLie [PaperLib.LinearMap.IsLeftBol mul tri] :
    LieSubalgebra R (BolEnvelopingLie mul tri) where
  carrier := { g : BolEnvelopingLie mul tri | g.pder ∈ innerSubmodule mul tri }
  zero_mem' := (innerSubmodule mul tri).zero_mem
  add_mem' ha hb := (innerSubmodule mul tri).add_mem ha hb
  smul_mem' r _ ha := (innerSubmodule mul tri).smul_mem r ha
  lie_mem' {a b} _ha hb := by
    change ⁅a, b⁆.pder ∈ innerSubmodule mul tri
    simp only [BolEnvelopingLie.lie_pder]
    exact add_mem (sub_mem (add_mem ((innerSubmodule mul tri).lie_mem hb)
      (innerPseudoderivation_mem_innerSubmodule mul tri a.vec b.vec))
      (innerPseudoderivation_mem_innerSubmodule mul tri a.pder.companion b.vec))
      (innerPseudoderivation_mem_innerSubmodule mul tri b.pder.companion a.vec)

theorem mem_standardEnvelopingLie_iff [PaperLib.LinearMap.IsLeftBol mul tri]
    (g : BolEnvelopingLie mul tri) :
    g ∈ standardEnvelopingLie mul tri ↔ g.pder ∈ innerSubmodule mul tri :=
  Iff.rfl

/-- Canonical Lie homomorphism `standardEnvelopingLie →ₗ⁅R⁆ LTSEnvelopingLie` sending
`(x, D, χ) ↦ (x - χ, D)`. -/
@[expose] def standardToLTSEnvelope [hL : PaperLib.LinearMap.IsLeftBol mul tri] :
    standardEnvelopingLie mul tri →ₗ⁅R⁆
      PaperLib.LinearMap.LTSEnvelopingLie tri hL.toIsLieTripleSystem where
  toFun g := ⟨g.1.vec - g.1.pder.companion,
    ⟨g.1.pder.toLinearMap, toLinearMap_mem_ltsInnerSubalgebra_of_mem_innerSubmodule mul tri g.2⟩⟩
  map_add' _ _ := PaperLib.LinearMap.LTSEnvelopingLie.ext
    (by simp [sub_add_sub_comm]) (Subtype.ext rfl)
  map_smul' _ _ := PaperLib.LinearMap.LTSEnvelopingLie.ext (by simp [smul_sub]) (Subtype.ext rfl)
  map_lie' {a b} := by
    have h := BolEnvelopingLie.toLTSDerivLinear_lie mul tri a.1 b.1
    refine PaperLib.LinearMap.LTSEnvelopingLie.ext ?_ (Subtype.ext ?_)
    · simpa using congrArg PaperLib.LinearMap.LTSDerivEnvelopingLie.vec h
    · simpa using congrArg (fun x ↦ x.deriv.1) h

@[simp, grind =] theorem standardToLTSEnvelope_vec [PaperLib.LinearMap.IsLeftBol mul tri]
    (g : standardEnvelopingLie mul tri) :
    (standardToLTSEnvelope mul tri g).vec = g.1.vec - g.1.pder.companion := rfl

@[simp, grind =] theorem standardToLTSEnvelope_inner [PaperLib.LinearMap.IsLeftBol mul tri]
    (g : standardEnvelopingLie mul tri) :
    ((standardToLTSEnvelope mul tri g).inner : Module.End R T) =
      g.1.pder.toLinearMap := rfl

/-- Surjectivity of `PaperLib.BolAlgebra.standardToLTSEnvelope` onto
`PaperLib.LinearMap.LTSEnvelopingLie`. -/
theorem surjective_standardToLTSEnvelope [hL : PaperLib.LinearMap.IsLeftBol mul tri] :
    Function.Surjective (standardToLTSEnvelope mul tri) := by
  rintro ⟨z, ⟨D, t, rfl⟩⟩
  let P := innerTensorMap mul tri t
  refine ⟨⟨⟨z + P.companion, P⟩, innerTensorMap_mem_innerSubmodule mul tri t⟩, ?_⟩
  refine PaperLib.LinearMap.LTSEnvelopingLie.ext ?_ (Subtype.ext ?_) <;> simp [P]

/-- Canonical Lie homomorphism `BolEnvelopingLie →ₗ⁅R⁆ LTSEnvelopingLie` when every
pseudoderivation has inner linear part. -/
@[expose] def toLTSEnvelopeOfInner [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    (hinner : ∀ P : Pseudoderivation mul tri,
      P.toLinearMap ∈ PaperLib.LinearMap.ltsInnerSubalgebra tri hL.toIsLieTripleSystem) :
    BolEnvelopingLie mul tri →ₗ⁅R⁆
      PaperLib.LinearMap.LTSEnvelopingLie tri hL.toIsLieTripleSystem where
  toFun g := ⟨g.vec - g.pder.companion, ⟨g.pder.toLinearMap, hinner g.pder⟩⟩
  map_add' _ _ := PaperLib.LinearMap.LTSEnvelopingLie.ext
    (by simp [sub_add_sub_comm]) (Subtype.ext rfl)
  map_smul' _ _ := PaperLib.LinearMap.LTSEnvelopingLie.ext (by simp [smul_sub]) (Subtype.ext rfl)
  map_lie' {a b} := by
    have h := BolEnvelopingLie.toLTSDerivLinear_lie mul tri a b
    refine PaperLib.LinearMap.LTSEnvelopingLie.ext ?_ (Subtype.ext ?_)
    · simpa using congrArg PaperLib.LinearMap.LTSDerivEnvelopingLie.vec h
    · simpa using congrArg (fun x ↦ x.deriv.1) h

/-- Pullback of `PaperLib.LinearMap.ltsEnvelopeForm` onto `standardEnvelopingLie`. -/
@[expose] noncomputable def standardEnvelopeForm [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    (b : BilinForm R T) (hbr : PaperLib.LinearMap.IsRightInvariant b tri) :
    BilinForm R (standardEnvelopingLie mul tri) :=
  (PaperLib.LinearMap.ltsEnvelopeForm tri hL.toIsLieTripleSystem b hbr).compl₁₂
    (standardToLTSEnvelope mul tri).toLinearMap
    (standardToLTSEnvelope mul tri).toLinearMap

theorem standardEnvelopeForm_def [hL : PaperLib.LinearMap.IsLeftBol mul tri] (b : BilinForm R T)
    (hbr : PaperLib.LinearMap.IsRightInvariant b tri)
    (g₁ g₂ : standardEnvelopingLie mul tri) :
    standardEnvelopeForm mul tri b hbr g₁ g₂ =
      PaperLib.LinearMap.ltsEnvelopeForm tri hL.toIsLieTripleSystem b hbr
        (standardToLTSEnvelope mul tri g₁) (standardToLTSEnvelope mul tri g₂) := rfl

@[simp, grind =] theorem standardEnvelopeForm_apply [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    (b : BilinForm R T) (hbr : PaperLib.LinearMap.IsRightInvariant b tri)
    (g₁ g₂ : standardEnvelopingLie mul tri) :
    standardEnvelopeForm mul tri b hbr g₁ g₂ =
      b (g₁.1.vec - g₁.1.pder.companion) (g₂.1.vec - g₂.1.pder.companion) +
        PaperLib.LinearMap.ltsInnerForm tri hL.toIsLieTripleSystem b hbr
          (standardToLTSEnvelope mul tri g₁).inner
          (standardToLTSEnvelope mul tri g₂).inner := rfl

/-- Any element in the kernel of `standardToLTSEnvelope` lies in the radical of
`standardEnvelopeForm`. -/
theorem standardEnvelopeForm_eq_zero_of_mem_ker [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    (b : BilinForm R T) (hbr : PaperLib.LinearMap.IsRightInvariant b tri)
    {g₁ : standardEnvelopingLie mul tri}
    (hg₁ : standardToLTSEnvelope mul tri g₁ = 0)
    (g₂ : standardEnvelopingLie mul tri) :
    standardEnvelopeForm mul tri b hbr g₁ g₂ = 0 := by
  rw [standardEnvelopeForm_def, hg₁, map_zero, _root_.LinearMap.zero_apply]

/-- Symmetry of `PaperLib.BolAlgebra.standardEnvelopeForm`. -/
theorem isSymm_standardEnvelopeForm [hL : PaperLib.LinearMap.IsLeftBol mul tri] (b : BilinForm R T)
    (hbs : b.IsSymm) (hbr : PaperLib.LinearMap.IsRightInvariant b tri) :
    (standardEnvelopeForm mul tri b hbr).IsSymm := ⟨fun _ _ ↦
  (PaperLib.LinearMap.isSymm_ltsEnvelopeForm tri hL.toIsLieTripleSystem b hbs hbr).eq _ _⟩

/-- Lie invariance of `PaperLib.BolAlgebra.standardEnvelopeForm`. -/
theorem lieInvariant_standardEnvelopeForm [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    (b : BilinForm R T) (hbs : b.IsSymm) (hbr : PaperLib.LinearMap.IsRightInvariant b tri) :
    (standardEnvelopeForm mul tri b hbr).lieInvariant
      (standardEnvelopingLie mul tri) := fun g₁ g₂ g₃ ↦ by
  simp only [standardEnvelopeForm_def, LieHom.map_lie]
  exact PaperLib.LinearMap.lieInvariant_ltsEnvelopeForm tri hL.toIsLieTripleSystem b hbs hbr _ _ _

/-- Pullback of `PaperLib.LinearMap.ltsEnvelopeForm` onto `BolEnvelopingLie` when all
pseudoderivations have inner linear part. -/
@[expose] noncomputable def bolEnvelopeForm [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    (hinner : ∀ P : Pseudoderivation mul tri,
      P.toLinearMap ∈ PaperLib.LinearMap.ltsInnerSubalgebra tri hL.toIsLieTripleSystem)
    (b : BilinForm R T) (hbr : PaperLib.LinearMap.IsRightInvariant b tri) :
    BilinForm R (BolEnvelopingLie mul tri) :=
  (PaperLib.LinearMap.ltsEnvelopeForm tri hL.toIsLieTripleSystem b hbr).compl₁₂
    (toLTSEnvelopeOfInner mul tri hinner).toLinearMap
    (toLTSEnvelopeOfInner mul tri hinner).toLinearMap

theorem bolEnvelopeForm_def [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    (hinner : ∀ P : Pseudoderivation mul tri,
      P.toLinearMap ∈ PaperLib.LinearMap.ltsInnerSubalgebra tri hL.toIsLieTripleSystem)
    (b : BilinForm R T) (hbr : PaperLib.LinearMap.IsRightInvariant b tri)
    (g₁ g₂ : BolEnvelopingLie mul tri) :
    bolEnvelopeForm mul tri hinner b hbr g₁ g₂ =
      PaperLib.LinearMap.ltsEnvelopeForm tri hL.toIsLieTripleSystem b hbr
        (toLTSEnvelopeOfInner mul tri hinner g₁) (toLTSEnvelopeOfInner mul tri hinner g₂) := rfl

/-- Symmetry of `PaperLib.BolAlgebra.bolEnvelopeForm`. -/
theorem isSymm_bolEnvelopeForm [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    (hinner : ∀ P : Pseudoderivation mul tri,
      P.toLinearMap ∈ PaperLib.LinearMap.ltsInnerSubalgebra tri hL.toIsLieTripleSystem)
    (b : BilinForm R T) (hbs : b.IsSymm) (hbr : PaperLib.LinearMap.IsRightInvariant b tri) :
    (bolEnvelopeForm mul tri hinner b hbr).IsSymm := ⟨fun _ _ ↦
  (PaperLib.LinearMap.isSymm_ltsEnvelopeForm tri hL.toIsLieTripleSystem b hbs hbr).eq _ _⟩

/-- Lie invariance of `PaperLib.BolAlgebra.bolEnvelopeForm`. -/
theorem lieInvariant_bolEnvelopeForm [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    (hinner : ∀ P : Pseudoderivation mul tri,
      P.toLinearMap ∈ PaperLib.LinearMap.ltsInnerSubalgebra tri hL.toIsLieTripleSystem)
    (b : BilinForm R T) (hbs : b.IsSymm) (hbr : PaperLib.LinearMap.IsRightInvariant b tri) :
    (bolEnvelopeForm mul tri hinner b hbr).lieInvariant
      (BolEnvelopingLie mul tri) := fun g₁ g₂ g₃ ↦ by
  simp only [bolEnvelopeForm_def, LieHom.map_lie]
  exact PaperLib.LinearMap.lieInvariant_ltsEnvelopeForm tri hL.toIsLieTripleSystem b hbs hbr _ _ _

end InnerAndSubalgebras

end PseudoderivationsAndEnveloping

/-! ### Part 3: Pseudoderivation Phi Forms and Splitting Exact Sequence -/

section PhiPderAndExact

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- Left-invariance of `phiBilinForm b P.toLinearMap` for any pseudoderivation `P` when `b` is
left-invariant. -/
theorem phiBilinForm_isLeftInvariant {mul : T →ₗ[R] T →ₗ[R] T} {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T}
    {b : BilinForm R T} (hbl : PaperLib.LinearMap.IsLeftInvariant b tri)
    (P : Pseudoderivation mul tri) :
    PaperLib.LinearMap.IsLeftInvariant (PaperLib.LinearMap.phiBilinForm b P.toLinearMap) tri :=
  PaperLib.LinearMap.phiBilinForm_isLeftInvariant_of_ltsDeriv hbl P.map_tri'

/-- Right-invariance of `phiBilinForm b P.toLinearMap` for any pseudoderivation `P` when `b` is
right-invariant. -/
theorem phiBilinForm_isRightInvariant {mul : T →ₗ[R] T →ₗ[R] T}
    {tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T} {b : BilinForm R T}
    (hbr : PaperLib.LinearMap.IsRightInvariant b tri) (P : Pseudoderivation mul tri) :
    PaperLib.LinearMap.IsRightInvariant (PaperLib.LinearMap.phiBilinForm b P.toLinearMap) tri :=
  PaperLib.LinearMap.phiBilinForm_isRightInvariant_of_ltsDeriv hbr P.map_tri'

/-- `mul`-associativity of `phiBilinForm b P.toLinearMap` is equivalent to `b`-skewness of every
Bol companion operator `PaperLib.LinearMap.bolR tri mul w P.companion`. -/
theorem phiBilinForm_isMulAssociative_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) [hL : PaperLib.LinearMap.IsLeftBol mul tri]
    {b : BilinForm R T} (hba : PaperLib.LinearMap.IsMulAssociative b mul)
    (P : Pseudoderivation mul tri) :
    PaperLib.LinearMap.IsMulAssociative (PaperLib.LinearMap.phiBilinForm b P.toLinearMap) mul ↔
      ∀ w : T, PaperLib.LinearMap.IsEndSkew b (PaperLib.LinearMap.bolR tri mul w P.companion) := by
  have hid : ∀ x y z : T,
      PaperLib.LinearMap.phiBilinForm b P.toLinearMap (mul x y) z -
        PaperLib.LinearMap.phiBilinForm b P.toLinearMap x (mul y z) =
      b (PaperLib.LinearMap.bolR tri mul y P.companion x) z +
        b x (PaperLib.LinearMap.bolR tri mul y P.companion z) := fun x y z ↦ by
    simp only [PaperLib.LinearMap.phiBilinForm_apply, PaperLib.LinearMap.bolR_apply, P.map_mul,
      map_sub, map_add, _root_.LinearMap.sub_apply, _root_.LinearMap.add_apply]
    rw [hba (P.toLinearMap x) y z, hba x (P.toLinearMap y) z, hba x y (P.toLinearMap z),
      hL.tri_skew_left z y P.companion, hL.mul_skew y z]
    simp only [map_neg, _root_.LinearMap.neg_apply]
    abel
  simp only [PaperLib.LinearMap.isMulAssociative_iff, PaperLib.LinearMap.isEndSkew_iff]
  refine ⟨fun h w x z ↦ by rw [← hid x w z, h x w z, sub_self],
    fun h x y z ↦ sub_eq_zero.mp (by rw [hid x y z, h y x z])⟩

/-- Linear map `phiPderMap : Pseudoderivation mul tri →ₗ[R] BilinForm R T` sending
`P ↦ phiBilinForm b P.toLinearMap`. -/
@[expose] def phiPderMap (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (b : BilinForm R T) : Pseudoderivation mul tri →ₗ[R] BilinForm R T where
  toFun P := PaperLib.LinearMap.phiBilinForm b P.toLinearMap
  map_add' _ _ := by simp [Pseudoderivation.add_toLinearMap]
  map_smul' _ _ := by simp [Pseudoderivation.smul_toLinearMap]

theorem phiPderMap_def (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (b : BilinForm R T) (P : Pseudoderivation mul tri) :
    phiPderMap mul tri b P = PaperLib.LinearMap.phiBilinForm b P.toLinearMap := rfl

@[simp, grind =] theorem phiPderMap_apply (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (b : BilinForm R T) (P : Pseudoderivation mul tri) :
    phiPderMap mul tri b P = PaperLib.LinearMap.phiBilinForm b P.toLinearMap := rfl

/-- The submodule of `b`-skew pseudoderivations `{ P | IsEndSkew b P.toLinearMap }`. -/
@[expose] def pderSkewSubmodule (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (b : BilinForm R T) : Submodule R (Pseudoderivation mul tri) :=
  _root_.LinearMap.ker (phiPderMap mul tri b)

theorem pderSkewSubmodule_def (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (b : BilinForm R T) :
    pderSkewSubmodule mul tri b = _root_.LinearMap.ker (phiPderMap mul tri b) := rfl

@[simp, grind =] theorem mem_pderSkewSubmodule_iff (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (b : BilinForm R T) (P : Pseudoderivation mul tri) :
    P ∈ pderSkewSubmodule mul tri b ↔ PaperLib.LinearMap.IsEndSkew b P.toLinearMap := by
  simp [pderSkewSubmodule, _root_.LinearMap.mem_ker, PaperLib.LinearMap.phiBilinForm_eq_zero_iff]

/-- Exactness of `0 → Pder_skew(T, b) → Pder(T) → BilinForm R T`. -/
theorem exact_pderSkew_phiPderMap (mul : T →ₗ[R] T →ₗ[R] T) (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T)
    (b : BilinForm R T) :
    Function.Exact (pderSkewSubmodule mul tri b).subtype (phiPderMap mul tri b) := by
  rw [_root_.LinearMap.exact_iff, Submodule.range_subtype]
  rfl

/-- Exactness onto the image `0 → Pder_skew(T, b) → Pder(T) → Im(Φ) → 0`. -/
theorem exact_pderSkew_phiPderMap_rangeRestrict (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (b : BilinForm R T) :
    Function.Exact (pderSkewSubmodule mul tri b).subtype (phiPderMap mul tri b).rangeRestrict := by
  rw [_root_.LinearMap.exact_iff, Submodule.range_subtype]
  ext P; simp [pderSkewSubmodule, _root_.LinearMap.mem_ker]

/-- Canonical quotient isomorphism `Pder(T) ⧸ Pder_skew(T, b) ≃ₗ[R] range (phiPderMap)`. -/
noncomputable def quotientPderSkewEquivRange (mul : T →ₗ[R] T →ₗ[R] T)
    (tri : T →ₗ[R] T →ₗ[R] T →ₗ[R] T) (b : BilinForm R T) :
    (Pseudoderivation mul tri ⧸ pderSkewSubmodule mul tri b) ≃ₗ[R]
      _root_.LinearMap.range (phiPderMap mul tri b) := by
  let _ : AddCommGroup (T →ₗ[R] R) := inferInstance
  let _ : Module R (T →ₗ[R] R) := inferInstance
  let _ : AddCommGroup (BilinForm R T) := inferInstance
  let _ : Module R (BilinForm R T) := inferInstance
  exact _root_.LinearMap.quotKerEquivRange (phiPderMap mul tri b)

/-- Splitting of the exact sequence `0 → Pder_skew(T, b) → Pder(T) → Im(Φ) → 0` over a field `K`.
-/
theorem exists_pderSkewSplitEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (mul : V →ₗ[K] V →ₗ[K] V) (tri : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (b : BilinForm K V) :
    ∃ e : Pseudoderivation mul tri ≃ₗ[K]
        pderSkewSubmodule mul tri b × _root_.LinearMap.range (phiPderMap mul tri b),
      (pderSkewSubmodule mul tri b).subtype = e.symm.toLinearMap ∘ₗ _root_.LinearMap.inl K _ _ ∧
      (phiPderMap mul tri b).rangeRestrict = _root_.LinearMap.snd K _ _ ∘ₗ e.toLinearMap := by
  let _ : AddCommGroup (V →ₗ[K] K) := inferInstance
  let _ : Module K (V →ₗ[K] K) := inferInstance
  let _ : AddCommGroup (BilinForm K V) := inferInstance
  let _ : Module K (BilinForm K V) := inferInstance
  have hex := exact_pderSkew_phiPderMap_rangeRestrict mul tri b
  obtain ⟨l, hl⟩ := (phiPderMap mul tri b).rangeRestrict.exists_rightInverse_of_surjective
    (_root_.LinearMap.range_rangeRestrict _)
  exact ⟨(hex.splitSurjectiveEquiv (Submodule.injective_subtype _) ⟨l, hl⟩).1,
    (hex.splitSurjectiveEquiv (Submodule.injective_subtype _) ⟨l, hl⟩).2⟩

/-- Chosen splitting equivalence `Pder(T) ≃ₗ[K] Pder_skew(T, b) × Im(Φ)` over a field `K`. -/
noncomputable def pderSkewSplitEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (mul : V →ₗ[K] V →ₗ[K] V) (tri : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (b : BilinForm K V) :
    Pseudoderivation mul tri ≃ₗ[K]
      pderSkewSubmodule mul tri b × _root_.LinearMap.range (phiPderMap mul tri b) :=
  (exists_pderSkewSplitEquiv mul tri b).choose

/-- Defining splitting identities for `PaperLib.BolAlgebra.pderSkewSplitEquiv`. -/
theorem pderSkewSplitEquiv_spec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (mul : V →ₗ[K] V →ₗ[K] V) (tri : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (b : BilinForm K V) :
    (pderSkewSubmodule mul tri b).subtype =
        (pderSkewSplitEquiv mul tri b).symm.toLinearMap ∘ₗ _root_.LinearMap.inl K _ _ ∧
      (phiPderMap mul tri b).rangeRestrict =
        _root_.LinearMap.snd K _ _ ∘ₗ (pderSkewSplitEquiv mul tri b).toLinearMap :=
  (exists_pderSkewSplitEquiv mul tri b).choose_spec

end PhiPderAndExact

end PaperLib.BolAlgebra
