module

public import PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.BraidedKaroubi
public import PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.LefschetzCancellation

/-!
# Motivic Poincaré Duality Shifts and Twisted Hom Gradings

Formalizes $\mathbb{Z}$-indexed Tate twist families (`PaperLib.AlgebraicGeometry.TateLineBundle`),
duals and adjunction bijections for twisted objects $(X(m))^\vee \cong X^\vee(-m)$, motivic
Poincaré duality shifts $X^\vee \cong X(d)$
(`PaperLib.AlgebraicGeometry.TateLineBundle.HasMotivicPoincareDuality`) with Chow-motive hom-degree
bijections and tensor/twist dimension laws, and domain-authentic positive and negative witnesses on
`PaperLib.CategoryTheory.GradedLine ℚ 1`. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.TateLineBundle`,
  `PaperLib.AlgebraicGeometry.trivialTateLineBundle`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.twistObj`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.twistZeroIso`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.twistAddIso`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.lineTensorNegIso`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.negTensorLineIso`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.twistHomShiftEquiv`.
- `PaperLib.AlgebraicGeometry.TateLineBundle.lineRightDualIso`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.twistedRightDualIsoLeft`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.twistedRightDualIso`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.twistedHomUnitEquiv`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.twistedHomUnitLeftDualEquiv`.
- `PaperLib.AlgebraicGeometry.TateLineBundle.HasMotivicPoincareDuality`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.poincareDualityHomEquiv`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.tensorPoincareDualityIso`,
  `PaperLib.AlgebraicGeometry.TateLineBundle.twistPoincareDualityIso`.
- `PaperLib.CategoryTheory.GradedLine.exactPairingNeg`,
  `PaperLib.CategoryTheory.GradedLine.instHasRightDual`,
  `PaperLib.CategoryTheory.GradedLine.instHasLeftDual`,
  `PaperLib.CategoryTheory.GradedLine.instRigidCategory`,
  `PaperLib.CategoryTheory.GradedLine.degreeTateLineBundle`.

## Main results

- `PaperLib.AlgebraicGeometry.TateLineBundle.hasLefschetzCancellation_line`: every Tate object
  $T_m$ satisfies Lefschetz tensor cancellation.
- `PaperLib.AlgebraicGeometry.TateLineBundle.HasMotivicPoincareDuality.tensor`: motivic Poincaré
  duality is closed under tensor products with additive dimension $d_X + d_Y$.
- `PaperLib.AlgebraicGeometry.TateLineBundle.HasMotivicPoincareDuality.twist`: motivic Poincaré
  duality shifts dimension from $d_X$ to $d_X - 2k$ under twisting by $k$.
- `PaperLib.CategoryTheory.GradedLine.hasMotivicPoincareDuality_neg_two_mul`,
  `PaperLib.CategoryTheory.GradedLine.not_hasMotivicPoincareDuality_one_zero`: positive and
  negative nontrivial witnesses for motivic Poincaré duality on `GradedLine ℚ 1`.

## References

- Yu. I. Manin, *Correspondences, motifs and monoidal transformations*, Mathematics of the
  USSR-Sbornik **6** (1968), no. 4, 439–470, DOI: `10.1070/sm1968v006n04abeh001070`.
- A. J. Scholl, *Classical motives*, in *Motives (Seattle, WA, 1991), Part 1*, Proceedings of
  Symposia in Pure Mathematics, American Mathematical Society, 1994,
  DOI: `10.1090/pspum/055.1/1265529`.
- W. Fulton, *Intersection Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer,
  1998, DOI: `10.1007/978-1-4612-1700-8`.
- R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Colloquium Publications, American Mathematical Society, 2008, DOI: `10.1090/coll/056`.
- J. P. Murre, J. Nagel, and C. A. M. Peters, *Lectures on the Theory of Pure Motives*, University
  Lecture Series, American Mathematical Society, 2013, DOI: `10.1090/ulect/061`.

## Tags

Poincaré duality, Tate twist, Chow motives, rigid monoidal category, graded line
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.MonoidalCategory
open PaperLib.CategoryTheory

namespace PaperLib.AlgebraicGeometry

universe v u

/-! ### 3. Poincaré Duality Shifts and Motivic Hom Grading -/

/-- A $\mathbb{Z}$-indexed Tate twist family $(T_m)_{m \in \mathbb{Z}}$ in a monoidal category
$\mathcal{M}$, equipped with $T_0 \cong \mathbb{I}$ and $T_{m + n} \cong T_m \otimes T_n$. -/
@[ext] structure TateLineBundle (M : Type u) [Category.{v} M] [MonoidalCategory M] where
  /-- The $m$-th Tate object $T_m \in \mathcal{M}$. -/
  line : ℤ → M
  /-- Canonical identification $T_0 \cong \mathbb{I}$ with the monoidal unit. -/
  unitIso : line 0 ≅ 𝟙_ M
  /-- Canonical additivity isomorphism $T_{m + n} \cong T_m \otimes T_n$. -/
  addIso (m n : ℤ) : line (m + n) ≅ line m ⊗ line n

namespace TateLineBundle
section Monoidal
variable {M : Type u} [Category.{v} M] [MonoidalCategory M] (T : TateLineBundle M)

/-- The $m$-th Tate twist $X(m) := X \otimes T_m$ of an object $X \in \mathcal{M}$. -/
@[expose]
def twistObj (X : M) (m : ℤ) : M := X ⊗ T.line m

/-- Defining formula for `TateLineBundle.twistObj`. -/
@[grind =] theorem twistObj_def (X : M) (m : ℤ) : T.twistObj X m = X ⊗ T.line m := rfl

/-- Canonical identification $X(0) = X \otimes T_0 \cong X$. -/
@[expose]
def twistZeroIso (X : M) : T.twistObj X 0 ≅ X := whiskerLeftIso X T.unitIso ≪≫ ρ_ X

/-- Canonical associativity/additivity identification $(X(m))(n) \cong X(m + n)$. -/
@[expose]
def twistAddIso (X : M) (m n : ℤ) : T.twistObj (T.twistObj X m) n ≅ T.twistObj X (m + n) :=
  α_ X (T.line m) (T.line n) ≪≫ whiskerLeftIso X (T.addIso m n).symm

/-- Canonical right-inverse isomorphism $T_m \otimes T_{-m} \cong \mathbb{I}$. -/
@[expose]
def lineTensorNegIso (m : ℤ) : T.line m ⊗ T.line (-m) ≅ 𝟙_ M :=
  (T.addIso m (-m)).symm ≪≫ eqToIso (congrArg T.line (add_neg_cancel m)) ≪≫ T.unitIso

/-- Canonical left-inverse isomorphism $T_{-m} \otimes T_m \cong \mathbb{I}$. -/
@[expose]
def negTensorLineIso (m : ℤ) : T.line (-m) ⊗ T.line m ≅ 𝟙_ M :=
  (T.addIso (-m) m).symm ≪≫ eqToIso (congrArg T.line (neg_add_cancel m)) ≪≫ T.unitIso

/-- Every Tate object $T_m$ satisfies Lefschetz tensor cancellation. -/
theorem hasLefschetzCancellation_line (m : ℤ) : HasLefschetzCancellation (T.line m) :=
  HasLefschetzCancellation.of_tensorInverse (T.lineTensorNegIso m) (T.negTensorLineIso m)

/-- Hom-set twist cancellation $\mathrm{Hom}_{\mathcal{M}}(X(m), Y(n)) \simeq
\mathrm{Hom}_{\mathcal{M}}(X, Y(n - m))$ obtained by tensoring on the right with $T_{-m}$. -/
noncomputable def twistHomShiftEquiv (X Y : M) (m n : ℤ) :
    (T.twistObj X m ⟶ T.twistObj Y n) ≃ (X ⟶ T.twistObj Y (n - m)) :=
  ((tensorRightEquivalenceOfTensorInverse (T.negTensorLineIso m)
      (T.lineTensorNegIso m)).fullyFaithfulFunctor.homEquiv
        (X := T.twistObj X m) (Y := T.twistObj Y n)).trans
    ((α_ X (T.line m) (T.line (-m)) ≪≫ whiskerLeftIso X (T.lineTensorNegIso m) ≪≫ ρ_ X).homCongr
      (α_ Y (T.line n) (T.line (-m)) ≪≫ whiskerLeftIso Y (T.addIso n (-m)).symm ≪≫
        whiskerLeftIso Y (eqToIso (congrArg T.line (sub_eq_add_neg n m).symm))))
end Monoidal

section Rigid
variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [RigidCategory M] (T : TateLineBundle M)

/-- Canonical identification $T_m^\vee \cong T_{-m}$ of the right dual of $T_m$ with $T_{-m}$. -/
noncomputable def lineRightDualIso (m : ℤ) : (T.line m)ᘁ ≅ T.line (-m) :=
  (λ_ ((T.line m)ᘁ)).symm ≪≫ ((tensorRightAdjunction (T.line m) ((T.line m)ᘁ)).rightAdjointUniq
    (tensorRightEquivalenceOfTensorInverse (T.lineTensorNegIso m)
      (T.negTensorLineIso m)).toAdjunction).app (𝟙_ M) ≪≫ λ_ (T.line (-m))

/-- General (non-braided) canonical isomorphism $(X(m))^\vee \cong T_{-m} \otimes X^\vee$. -/
noncomputable def twistedRightDualIsoLeft (X : M) (m : ℤ) :
    (T.twistObj X m)ᘁ ≅ T.line (-m) ⊗ Xᘁ :=
  rightDualTensorIso X (T.line m) ≪≫ whiskerRightIso (T.lineRightDualIso m) Xᘁ

/-- Canonical isomorphism $(X(m))^\vee \cong X^\vee(-m)$ in a braided rigid monoidal category. -/
noncomputable def twistedRightDualIso [BraidedCategory M] (X : M) (m : ℤ) :
    (T.twistObj X m)ᘁ ≅ T.twistObj Xᘁ (-m) :=
  T.twistedRightDualIsoLeft X m ≪≫ β_ (T.line (-m)) Xᘁ

/-- Canonical adjunction bijection $\mathrm{Hom}_{\mathcal{M}}(X(m), Y(n)) \simeq
\mathrm{Hom}_{\mathcal{M}}(\mathbb{I}, X^\vee \otimes Y(n - m))$ in a braided rigid category. -/
noncomputable def twistedHomUnitEquiv [BraidedCategory M] (X Y : M) (m n : ℤ) :
    (T.twistObj X m ⟶ T.twistObj Y n) ≃ (𝟙_ M ⟶ Xᘁ ⊗ T.twistObj Y (n - m)) := by
  let _ : ExactPairing Xᘁ X := BraidedCategory.exactPairing_swap X Xᘁ
  exact (T.twistHomShiftEquiv X Y m n).trans (((ρ_ X).symm.homCongr (Iso.refl _)).trans
    (tensorLeftHomEquiv (𝟙_ M) Xᘁ X (T.twistObj Y (n - m))))

/-- General (non-braided) adjunction bijection $\mathrm{Hom}_{\mathcal{M}}(X(m), Y(n)) \simeq
\mathrm{Hom}_{\mathcal{M}}(\mathbb{I}, {^\vee X} \otimes Y(n - m))$ in any rigid category. -/
noncomputable def twistedHomUnitLeftDualEquiv (X Y : M) (m n : ℤ) :
    (T.twistObj X m ⟶ T.twistObj Y n) ≃ (𝟙_ M ⟶ (ᘁX) ⊗ T.twistObj Y (n - m)) :=
  (T.twistHomShiftEquiv X Y m n).trans (((ρ_ X).symm.homCongr (Iso.refl _)).trans
    (tensorLeftHomEquiv (𝟙_ M) (ᘁX) X (T.twistObj Y (n - m))))

/-- Motivic Poincaré duality of dimension $d \in \mathbb{Z}$ ($X^\vee \cong X(d)$). -/
@[expose]
def HasMotivicPoincareDuality (X : M) (d : ℤ) : Prop := Nonempty (Xᘁ ≅ T.twistObj X d)

/-- Characterization of `HasMotivicPoincareDuality X d` as existence of an isomorphism
$X^\vee \cong X(d)$. -/
@[simp, grind =] theorem hasMotivicPoincareDuality_iff (X : M) (d : ℤ) :
    T.HasMotivicPoincareDuality X d ↔ Nonempty (Xᘁ ≅ T.twistObj X d) := Iff.rfl

/-- Canonical hom-group grading bijection $\mathrm{Hom}_{\mathcal{M}}(X(m), Y(n)) \simeq
\mathrm{Hom}_{\mathcal{M}}(\mathbb{I}, (X \otimes Y)(d + n - m))$ induced by $X^\vee \cong X(d)$. -/
noncomputable def poincareDualityHomEquiv [BraidedCategory M] {X : M} {d : ℤ}
    (pX : Xᘁ ≅ T.twistObj X d) (Y : M) (m n : ℤ) :
    (T.twistObj X m ⟶ T.twistObj Y n) ≃ (𝟙_ M ⟶ T.twistObj (X ⊗ Y) (d + n - m)) :=
  let targetIso : Xᘁ ⊗ T.twistObj Y (n - m) ≅ T.twistObj (X ⊗ Y) (d + n - m) :=
    whiskerRightIso pX (T.twistObj Y (n - m)) ≪≫ α_ X (T.line d) (Y ⊗ T.line (n - m)) ≪≫
      whiskerLeftIso X ((α_ (T.line d) Y (T.line (n - m))).symm ≪≫
        whiskerRightIso (β_ (T.line d) Y) (T.line (n - m)) ≪≫ α_ Y (T.line d) (T.line (n - m)) ≪≫
        whiskerLeftIso Y ((T.addIso d (n - m)).symm ≪≫
          eqToIso (congrArg T.line (by omega : d + (n - m) = d + n - m)))) ≪≫
      (α_ X Y (T.line (d + n - m))).symm
  (T.twistedHomUnitEquiv X Y m n).trans ((Iso.refl (𝟙_ M)).homCongr targetIso)

/-- Poincaré duality isomorphism $(X \otimes Y)^\vee \cong (X \otimes Y)(d_X + d_Y)$. -/
noncomputable def tensorPoincareDualityIso [BraidedCategory M] {X Y : M} {dX dY : ℤ}
    (pX : Xᘁ ≅ T.twistObj X dX) (pY : Yᘁ ≅ T.twistObj Y dY) :
    (X ⊗ Y)ᘁ ≅ T.twistObj (X ⊗ Y) (dX + dY) :=
  rightDualTensorIso X Y ≪≫ β_ Yᘁ Xᘁ ≪≫ (pX ⊗ᵢ pY) ≪≫ α_ X (T.line dX) (Y ⊗ T.line dY) ≪≫
    whiskerLeftIso X ((α_ (T.line dX) Y (T.line dY)).symm ≪≫
      whiskerRightIso (β_ (T.line dX) Y) (T.line dY) ≪≫
      α_ Y (T.line dX) (T.line dY) ≪≫ whiskerLeftIso Y (T.addIso dX dY).symm) ≪≫
    (α_ X Y (T.line (dX + dY))).symm

/-- Motivic Poincaré duality is closed under tensor products with dimension $d_X + d_Y$. -/
theorem HasMotivicPoincareDuality.tensor [BraidedCategory M] {X Y : M} {dX dY : ℤ}
    (hX : T.HasMotivicPoincareDuality X dX) (hY : T.HasMotivicPoincareDuality Y dY) :
    T.HasMotivicPoincareDuality (X ⊗ Y) (dX + dY) := by
  rcases hX with ⟨pX⟩; rcases hY with ⟨pY⟩; exact ⟨T.tensorPoincareDualityIso pX pY⟩

/-- Poincaré duality isomorphism $(X(k))^\vee \cong (X(k))(d_X - 2k)$ under Tate shift. -/
noncomputable def twistPoincareDualityIso [BraidedCategory M] {X : M} {dX : ℤ}
    (pX : Xᘁ ≅ T.twistObj X dX) (k : ℤ) :
    (T.twistObj X k)ᘁ ≅ T.twistObj (T.twistObj X k) (dX - 2 * k) :=
  T.twistedRightDualIso X k ≪≫ whiskerRightIso pX (T.line (-k)) ≪≫ T.twistAddIso X dX (-k) ≪≫
    whiskerLeftIso X (eqToIso (congrArg T.line (by omega : dX + -k = k + (dX - 2 * k)))) ≪≫
    (T.twistAddIso X k (dX - 2 * k)).symm

/-- Motivic Poincaré duality shifts dimension from $d_X$ to $d_X - 2k$ upon twisting by $k$. -/
theorem HasMotivicPoincareDuality.twist [BraidedCategory M] {X : M} {dX : ℤ}
    (hX : T.HasMotivicPoincareDuality X dX) (k : ℤ) :
    T.HasMotivicPoincareDuality (T.twistObj X k) (dX - 2 * k) := by
  rcases hX with ⟨pX⟩; exact ⟨T.twistPoincareDualityIso pX k⟩
end Rigid
end TateLineBundle

/-- Trivial unit `TateLineBundle` sending every $m \in \mathbb{Z}$ to $\mathbb{I}$. -/
@[expose, simps] def trivialTateLineBundle (M : Type u) [Category.{v} M] [MonoidalCategory M] :
    TateLineBundle M where
  line _ := 𝟙_ M
  unitIso := Iso.refl (𝟙_ M)
  addIso _ _ := (λ_ (𝟙_ M)).symm

end PaperLib.AlgebraicGeometry

namespace PaperLib.CategoryTheory.GradedLine

section Rigid
variable {R : Type*} [CommRing R] {q : Rˣ}

/-- Exact pairing between `X : GradedLine R q` and `⟨-X.deg⟩` via scalar multiplication. -/
@[expose, instance_reducible]
def exactPairingNeg (X : GradedLine R q) : ExactPairing X ⟨-X.deg⟩ where
  coevaluation' := (mkIso (add_neg_cancel X.deg).symm 1).hom
  evaluation' := (mkIso (neg_add_cancel X.deg) 1).hom
  coevaluation_evaluation' := by ext; simp
  evaluation_coevaluation' := by ext; simp

/-- Right dual `⟨-X.deg⟩` on `GradedLine R q`. -/
instance instHasRightDual (X : GradedLine R q) : HasRightDual X where
  rightDual := ⟨-X.deg⟩
  exact := exactPairingNeg X

/-- Degree of the right dual `Xᘁ` in `GradedLine R q`. -/
@[simp, grind =] theorem rightDual_deg (X : GradedLine R q) : (Xᘁ).deg = -X.deg := rfl

/-- Left dual `⟨-X.deg⟩` on `GradedLine R q`. -/
instance instHasLeftDual (X : GradedLine R q) : HasLeftDual X where
  leftDual := ⟨-X.deg⟩
  exact :=
    { coevaluation' := (mkIso (neg_add_cancel X.deg).symm 1).hom
      evaluation' := (mkIso (add_neg_cancel X.deg) 1).hom
      coevaluation_evaluation' := by ext; simp
      evaluation_coevaluation' := by ext; simp }

/-- `GradedLine R q` is a rigid monoidal category. -/
instance instRigidCategory : RigidCategory (GradedLine R q) where

/-- Canonical degree-shifting `TateLineBundle` on `GradedLine R q` sending `m ↦ ⟨m⟩`. -/
@[expose]
def degreeTateLineBundle : PaperLib.AlgebraicGeometry.TateLineBundle (GradedLine R q) where
  line m := GradedLine.mk m
  unitIso := Iso.refl (GradedLine.mk 0)
  addIso m n := Iso.refl (GradedLine.mk (m + n))

/-- The $m$-th line of `GradedLine.degreeTateLineBundle` is `GradedLine.mk m`. -/
@[simp, grind =] theorem degreeTateLineBundle_line (m : ℤ) :
    (degreeTateLineBundle (R := R) (q := q)).line m = GradedLine.mk m := rfl

/-- Positive `[Nontrivial]` witness for `HasMotivicPoincareDuality`: in `GradedLine ℚ 1`, the
degree-`d` line `⟨d⟩` satisfies motivic Poincaré duality of dimension `-2 * d`
(`(⟨d⟩)ᘁ = ⟨-d⟩ ≅ ⟨d⟩ ⊗ ⟨-2 * d⟩`). -/
theorem hasMotivicPoincareDuality_neg_two_mul (d : ℤ) :
    (degreeTateLineBundle (R := ℚ) (q := 1)).HasMotivicPoincareDuality ⟨d⟩ (-2 * d) :=
  ⟨mkIso (by simp [PaperLib.AlgebraicGeometry.TateLineBundle.twistObj_def]; omega) 1⟩

/-- Negative `[Nontrivial]` witness for `HasMotivicPoincareDuality`: in `GradedLine ℚ 1`, the
degree-`1` line `⟨1⟩` does not satisfy motivic Poincaré duality of dimension `0`
(`(⟨1⟩)ᘁ = ⟨-1⟩ ≇ ⟨1⟩ ⊗ ⟨0⟩`). -/
theorem not_hasMotivicPoincareDuality_one_zero :
    ¬ (degreeTateLineBundle (R := ℚ) (q := 1)).HasMotivicPoincareDuality ⟨1⟩ 0 := by
  rintro ⟨e⟩
  have hdeg : ((⟨1⟩ : GradedLine ℚ 1)ᘁ).deg ≠
      ((degreeTateLineBundle (R := ℚ) (q := 1)).twistObj ⟨1⟩ 0).deg := by
    simp [PaperLib.AlgebraicGeometry.TateLineBundle.twistObj_def]
  have h0 : e.hom.val = 0 := e.hom.eq_zero_of_ne hdeg
  have hid : Hom.val (e.hom ≫ e.inv) = Hom.val (𝟙 ((⟨1⟩ : GradedLine ℚ 1)ᘁ)) :=
    congrArg Hom.val e.hom_inv_id
  rw [comp_val, h0, zero_mul, id_val] at hid
  exact zero_ne_one hid

end Rigid
end PaperLib.CategoryTheory.GradedLine
