module

public import PaperLib.GroupTheory.Semigroup.BiorderedSet
public import PaperLib.GroupTheory.Semigroup.ReesQuotient

import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Sandwich Sets, Regular Biordered Sets, and Singular Squares

Sandwich sets $\mathcal{S}(e, f)$, regular biordered sets (`Semigroup.IsRegularBiorderedSet`),
idempotent squares (`Semigroup.IsIdempotentSquare`), and Nambooripad's LR-, RL-, UD-, and
DU-singular squares (`Semigroup.IsLRSingularSquare`, `Semigroup.IsRLSingularSquare`,
`Semigroup.IsUDSingularSquare`, `Semigroup.IsDUSingularSquare`, `Semigroup.IsSingularSquare`),
together with absorption, order, constructibility, symmetry, rectangular-band collapse,
`MulOpposite`/`MulEquiv` invariance, and nontrivial examples.

## Main declarations

- `Semigroup.sandwichSet`, `Semigroup.greenLLE_and_greenRLE_of_mem_sandwichSet`,
  `Semigroup.biorderL_and_biorderR_of_mem_sandwichSet`,
  `Semigroup.isSemigroupInverse_of_mem_sandwichSet`,
  `Semigroup.isIdempotentElem_mul_of_mem_sandwichSet`, `Semigroup.IsRegularBiorderedSet`,
  `Semigroup.IsRegular.isRegularBiorderedSet`: sandwich sets and regular biordered sets.
- `Semigroup.IsIdempotentSquare`, `Semigroup.IsIdempotentSquare.swap_lr`,
  `Semigroup.IsIdempotentSquare.swap_ud`, `Semigroup.IsIdempotentSquare.eq_top_iff_eq_bottom`,
  `Semigroup.IsIdempotentSquare.eq_left_iff_eq_right`: idempotent squares and degeneracy.
- `Semigroup.IsLRSingularSquareWith`, `Semigroup.IsLRSingularSquare`,
  `Semigroup.IsRLSingularSquareWith`, `Semigroup.IsRLSingularSquare`,
  `Semigroup.IsUDSingularSquareWith`, `Semigroup.IsUDSingularSquare`,
  `Semigroup.IsDUSingularSquareWith`, `Semigroup.IsDUSingularSquare`,
  `Semigroup.IsSingularSquare`, `Semigroup.IsSingularSquare.isIdempotentSquare`,
  `Semigroup.IsSingularSquare.swap_lr`, `Semigroup.IsSingularSquare.swap_ud`: singular squares and
  symmetries.
- `Semigroup.IsLRSingularSquareWith.mul_right_eq`,
  `Semigroup.IsLRSingularSquareWith.le_idempotentPoset`,
  `Semigroup.IsIdempotentSquare.lr_mul_eq_iff_of_mul_left`,
  `Semigroup.isLRSingularSquareWith_of_greenL`, `Semigroup.IsUDSingularSquareWith.mul_bottom_eq`,
  `Semigroup.IsUDSingularSquareWith.le_idempotentPoset`,
  `Semigroup.IsIdempotentSquare.ud_mul_eq_iff_of_mul_right`,
  `Semigroup.isUDSingularSquareWith_of_greenR`,
  `Semigroup.IsRectangularBand.eq_of_isSingularSquare`:
  absorption, natural-order, constructibility, and rectangular-band collapse laws.
- `Semigroup.isSingularSquare_op_iff`, `MulEquiv.mem_sandwichSet_iff`,
  `MulEquiv.isRegularBiorderedSet_iff`, `MulEquiv.isIdempotentSquare_iff`,
  `MulEquiv.isSingularSquare_iff`: `MulOpposite` and `MulEquiv` invariance.
- `Semigroup.rectangularBand_fin2_singularSquare_witnesses`,
  `Semigroup.endFin4_nontrivial_singularSquare_witnesses`,
  `Semigroup.not_isRegularBiorderedSet_matrixFin2Int`: nontrivial separation examples.
-/

@[expose] public section

namespace Semigroup

private lemma exists_op_iff {S : Type*} {P : Sᵐᵒᵖ → Prop} {Q : S → Prop}
    (h : ∀ u : S, P (MulOpposite.op u) ↔ Q u) : (∃ u, P u) ↔ (∃ u, Q u) :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u.unop, (h u.unop).mp (MulOpposite.op_unop u ▸ hu)⟩,
   fun ⟨u, hu⟩ ↦ ⟨MulOpposite.op u, (h u).mpr hu⟩⟩

/-! ### 1. Sandwich Sets and Regular Biordered Sets -/

section SandwichSets
variable {S : Type*} [Semigroup S]

/-- The *sandwich set* $\mathcal{S}(e, f) = \{h \in E(S) \mid e h f = e f \land f h e = h\}$. -/
def sandwichSet (e f : S) : Set S :=
  {h : S | IsIdempotentElem h ∧ e * h * f = e * f ∧ f * h * e = h}

lemma sandwichSet_def (e f : S) :
    sandwichSet e f = {h : S | IsIdempotentElem h ∧ e * h * f = e * f ∧ f * h * e = h} := rfl

@[simp, grind =] theorem mem_sandwichSet_iff {e f h : S} :
    h ∈ sandwichSet e f ↔ IsIdempotentElem h ∧ e * h * f = e * f ∧ f * h * e = h := Iff.rfl

/-- Every $h \in \mathcal{S}(e, f)$ for idempotents $e, f$ satisfies $h \le_{\mathcal{L}} e$ and
$h \le_{\mathcal{R}} f$. -/
theorem greenLLE_and_greenRLE_of_mem_sandwichSet {e f h : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hh : h ∈ sandwichSet e f) : GreenLLE h e ∧ GreenRLE h f := by
  rcases mem_sandwichSet_iff.mp hh with ⟨_, _, hfhe⟩
  refine ⟨?_, ?_⟩
  · have hhe : h * e = h := by
      calc h * e = (f * h * e) * e := by rw [hfhe]
        _ = f * h * (e * e) := by simp only [mul_assoc]
        _ = h := by rw [he.eq, hfhe]
    exact hhe ▸ greenLLE_mul_left h e
  · have hfh : f * h = h := by
      calc f * h = f * (f * h * e) := by rw [hfhe]
        _ = (f * f) * h * e := by simp only [mul_assoc]
        _ = h := by rw [hf.eq, hfhe]
    exact hfh ▸ greenRLE_mul_right f h

/-- Every $h \in \mathcal{S}(e, f)$ for idempotents $e, f \in E(S)$ satisfies $h \larr e$ and
$h \rarr f$ in the biorder pre-orders. -/
theorem biorderL_and_biorderR_of_mem_sandwichSet {e f h : IdempotentPoset S}
    (hh : h.val ∈ sandwichSet e.val f.val) : BiorderL h e ∧ BiorderR h f := by
  obtain ⟨hL, hR⟩ := greenLLE_and_greenRLE_of_mem_sandwichSet e.isIdempotent f.isIdempotent hh
  exact ⟨biorderL_iff_greenLLE.mpr hL, biorderR_iff_greenRLE.mpr hR⟩

/-- Every $h \in \mathcal{S}(e, f)$ for idempotents $e, f$ is a semigroup inverse of $e f$. -/
theorem isSemigroupInverse_of_mem_sandwichSet {e f h : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hh : h ∈ sandwichSet e f) : IsSemigroupInverse (e * f) h := by
  obtain ⟨hL, hR⟩ := greenLLE_and_greenRLE_of_mem_sandwichSet he hf hh
  have hhe := he.mul_eq_left_of_greenLLE hL
  have hfh := hf.mul_eq_right_of_greenRLE hR
  rcases mem_sandwichSet_iff.mp hh with ⟨hh_idem, hehf, _⟩
  refine isSemigroupInverse_iff.mpr ⟨?_, ?_⟩
  · calc (e * f) * h * (e * f) = e * ((f * h) * e * f) := by simp only [mul_assoc]
      _ = e * f := by rw [hfh, hhe, ← mul_assoc, hehf]
  · calc h * (e * f) * h = (h * e) * (f * h) := by simp only [mul_assoc]
      _ = h := by rw [hhe, hfh, hh_idem.eq]

/-- If $h \in \mathcal{S}(e, f)$ for idempotents $e, f$, then $e h$ and $h f$ are idempotents. -/
theorem isIdempotentElem_mul_of_mem_sandwichSet {e f h : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hh : h ∈ sandwichSet e f) :
    IsIdempotentElem (e * h) ∧ IsIdempotentElem (h * f) := by
  obtain ⟨hL, hR⟩ := greenLLE_and_greenRLE_of_mem_sandwichSet he hf hh
  exact ⟨by rw [IsIdempotentElem, mul_assoc e h (e * h), ← mul_assoc h e h,
      he.mul_eq_left_of_greenLLE hL, hh.1.eq],
    by rw [IsIdempotentElem, ← mul_assoc (h * f) h f, mul_assoc h f h,
      hf.mul_eq_right_of_greenRLE hR, hh.1.eq]⟩

/-- Opposite duality for `Semigroup.sandwichSet`: $\mathcal{S}_{S^{\mathrm{op}}}(f, e)$ mirrors
$\mathcal{S}_S(e, f)$. -/
@[grind =] theorem mem_sandwichSet_op_iff {e f h : S} :
    MulOpposite.op h ∈ sandwichSet (MulOpposite.op f) (MulOpposite.op e) ↔
      h ∈ sandwichSet e f := by
  simp only [mem_sandwichSet_iff, IsIdempotentElem, ← MulOpposite.op_mul,
    MulOpposite.op_inj, mul_assoc]

end SandwichSets

section RegularBiorderedSet

/-- A semigroup $S$ has a *regular biordered set* if every sandwich set $\mathcal{S}(e, f)$
($e, f \in E(S)$) is nonempty. -/
def IsRegularBiorderedSet (S : Type*) [Semigroup S] : Prop :=
  ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → (sandwichSet e f).Nonempty

lemma isRegularBiorderedSet_def (S : Type*) [Semigroup S] :
    IsRegularBiorderedSet S = ∀ ⦃e f : S⦄,
      IsIdempotentElem e → IsIdempotentElem f → (sandwichSet e f).Nonempty := rfl

@[simp, grind =] theorem isRegularBiorderedSet_iff {S : Type*} [Semigroup S] :
    IsRegularBiorderedSet S ↔ ∀ ⦃e f : S⦄,
      IsIdempotentElem e → IsIdempotentElem f → (sandwichSet e f).Nonempty := Iff.rfl

/-- `Semigroup.IsRegularBiorderedSet` is invariant under passing to `MulOpposite`. -/
theorem isRegularBiorderedSet_op_iff {S : Type*} [Semigroup S] :
    IsRegularBiorderedSet Sᵐᵒᵖ ↔ IsRegularBiorderedSet S := by
  refine ⟨fun h e f he hf ↦ ?_, fun h e f he hf ↦ ?_⟩
  · have hfe := h (e := MulOpposite.op f) (f := MulOpposite.op e)
      (by rw [IsIdempotentElem, ← MulOpposite.op_mul, hf.eq])
      (by rw [IsIdempotentElem, ← MulOpposite.op_mul, he.eq])
    exact (exists_op_iff fun _ ↦ mem_sandwichSet_op_iff).mp hfe
  · obtain ⟨w, hw⟩ := h (e := f.unop) (f := e.unop)
      (by rw [IsIdempotentElem, ← MulOpposite.unop_mul, hf.eq])
      (by rw [IsIdempotentElem, ← MulOpposite.unop_mul, he.eq])
    exact ⟨MulOpposite.op w, by
      simpa only [MulOpposite.op_unop] using mem_sandwichSet_op_iff.mpr hw⟩

/-- Every regular semigroup has a regular biordered set. -/
theorem IsRegular.isRegularBiorderedSet {S : Type*} [Semigroup S] (hS : IsRegular S) :
    IsRegularBiorderedSet S := fun e f he hf ↦ by
  obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (hS (e * f))
  rcases isSemigroupInverse_iff.mp hx with ⟨hx1, hx2⟩
  refine ⟨f * x * e, ?_, by simpa only [mul_assoc] using hx1,
    by simp only [← mul_assoc, hf.eq]; simp only [mul_assoc, he.eq]⟩
  calc (f * x * e) * (f * x * e) = f * (x * (e * f) * x) * e := by simp only [mul_assoc]
    _ = f * x * e := by rw [hx2]

end RegularBiorderedSet

/-! ### 2. Idempotent Squares and Singular Squares -/

section SingularSquares
variable {S : Type*} [Semigroup S]

/-- A *square of idempotents* $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ in $E(S)$:
$e, f, g, h \in E(S)$ with $e \mathrel{\mathcal{R}} f$, $g \mathrel{\mathcal{R}} h$,
$e \mathrel{\mathcal{L}} g$, and $f \mathrel{\mathcal{L}} h$. -/
def IsIdempotentSquare (e f g h : S) : Prop :=
  IsIdempotentElem e ∧ IsIdempotentElem f ∧ IsIdempotentElem g ∧ IsIdempotentElem h ∧
    GreenR e f ∧ GreenR g h ∧ GreenL e g ∧ GreenL f h

lemma isIdempotentSquare_def (e f g h : S) : IsIdempotentSquare e f g h =
    (IsIdempotentElem e ∧ IsIdempotentElem f ∧ IsIdempotentElem g ∧ IsIdempotentElem h ∧
      GreenR e f ∧ GreenR g h ∧ GreenL e g ∧ GreenL f h) := rfl

@[simp, grind =] theorem isIdempotentSquare_iff {e f g h : S} : IsIdempotentSquare e f g h ↔
    IsIdempotentElem e ∧ IsIdempotentElem f ∧ IsIdempotentElem g ∧ IsIdempotentElem h ∧
      GreenR e f ∧ GreenR g h ∧ GreenL e g ∧ GreenL f h := Iff.rfl

/-- Horizontal reflection symmetry of `Semigroup.IsIdempotentSquare`. -/
theorem IsIdempotentSquare.swap_lr {e f g h : S} (sq : IsIdempotentSquare e f g h) :
    IsIdempotentSquare f e h g := ⟨sq.2.1, sq.1, sq.2.2.2.1, sq.2.2.1,
  sq.2.2.2.2.1.symm, sq.2.2.2.2.2.1.symm, sq.2.2.2.2.2.2.2, sq.2.2.2.2.2.2.1⟩

/-- Vertical reflection symmetry of `Semigroup.IsIdempotentSquare`. -/
theorem IsIdempotentSquare.swap_ud {e f g h : S} (sq : IsIdempotentSquare e f g h) :
    IsIdempotentSquare g h e f := ⟨sq.2.2.1, sq.2.2.2.1, sq.1, sq.2.1,
  sq.2.2.2.2.2.1, sq.2.2.2.2.1, sq.2.2.2.2.2.2.1.symm, sq.2.2.2.2.2.2.2.symm⟩

/-- `MulOpposite` transposes an idempotent square by swapping $f$ and $g$. -/
@[grind =] theorem isIdempotentSquare_op_iff {e f g h : S} :
    IsIdempotentSquare (MulOpposite.op e) (MulOpposite.op g)
      (MulOpposite.op f) (MulOpposite.op h) ↔ IsIdempotentSquare e f g h := by
  simp only [isIdempotentSquare_iff, IsIdempotentElem, ← MulOpposite.op_mul,
    MulOpposite.op_inj, greenR_op_iff_greenL, greenL_op_iff_greenR]
  tauto

/-- Row degeneracy in an idempotent square: $e = f \iff g = h$. -/
theorem IsIdempotentSquare.eq_top_iff_eq_bottom {e f g h : S}
    (sq : IsIdempotentSquare e f g h) : e = f ↔ g = h :=
  ⟨fun hef ↦ eq_of_mem_greenHClass_of_isIdempotentElem sq.2.2.2.1
      ⟨sq.2.2.2.2.2.2.1.symm.trans (hef ▸ sq.2.2.2.2.2.2.2), sq.2.2.2.2.2.1⟩ sq.2.2.1,
   fun hgh ↦ eq_of_mem_greenHClass_of_isIdempotentElem sq.2.1
      ⟨sq.2.2.2.2.2.2.1.trans (hgh ▸ sq.2.2.2.2.2.2.2.symm), sq.2.2.2.2.1⟩ sq.1⟩

/-- Column degeneracy in an idempotent square: $e = g \iff f = h$. -/
theorem IsIdempotentSquare.eq_left_iff_eq_right {e f g h : S}
    (sq : IsIdempotentSquare e f g h) : e = g ↔ f = h :=
  ⟨fun heg ↦ eq_of_mem_greenHClass_of_isIdempotentElem sq.2.2.2.1
      ⟨sq.2.2.2.2.2.2.2, sq.2.2.2.2.1.symm.trans (heg ▸ sq.2.2.2.2.2.1)⟩ sq.2.1,
   fun hfh ↦ eq_of_mem_greenHClass_of_isIdempotentElem sq.2.2.1
      ⟨sq.2.2.2.2.2.2.1, sq.2.2.2.2.1.trans (hfh ▸ sq.2.2.2.2.2.1.symm)⟩ sq.1⟩

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is an LR singular square
singularised by $u \in E(S)$ ($u e = e$, $u g = g$, $e u = f$, $g u = h$). -/
def IsLRSingularSquareWith (e f g h u : S) : Prop :=
  IsIdempotentSquare e f g h ∧ IsIdempotentElem u ∧
    u * e = e ∧ u * g = g ∧ e * u = f ∧ g * u = h

lemma isLRSingularSquareWith_def (e f g h u : S) : IsLRSingularSquareWith e f g h u =
    (IsIdempotentSquare e f g h ∧ IsIdempotentElem u ∧
      u * e = e ∧ u * g = g ∧ e * u = f ∧ g * u = h) := rfl

@[simp, grind =] theorem isLRSingularSquareWith_iff {e f g h u : S} :
    IsLRSingularSquareWith e f g h u ↔ IsIdempotentSquare e f g h ∧ IsIdempotentElem u ∧
      u * e = e ∧ u * g = g ∧ e * u = f ∧ g * u = h := Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is an LR singular square. -/
def IsLRSingularSquare (e f g h : S) : Prop := ∃ u : S, IsLRSingularSquareWith e f g h u

lemma isLRSingularSquare_def (e f g h : S) :
    IsLRSingularSquare e f g h = ∃ u : S, IsLRSingularSquareWith e f g h u := rfl

theorem isLRSingularSquare_iff {e f g h : S} :
    IsLRSingularSquare e f g h ↔ ∃ u : S, IsLRSingularSquareWith e f g h u := Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is an RL singular square
singularised by $u \in E(S)$. -/
def IsRLSingularSquareWith (e f g h u : S) : Prop := IsLRSingularSquareWith f e h g u

lemma isRLSingularSquareWith_def (e f g h u : S) :
    IsRLSingularSquareWith e f g h u = IsLRSingularSquareWith f e h g u := rfl

@[simp, grind =] theorem isRLSingularSquareWith_iff {e f g h u : S} :
    IsRLSingularSquareWith e f g h u ↔ IsIdempotentSquare e f g h ∧ IsIdempotentElem u ∧
      u * f = f ∧ u * h = h ∧ f * u = e ∧ h * u = g := by
  simp only [IsRLSingularSquareWith, isLRSingularSquareWith_iff]
  exact and_congr ⟨fun sq ↦ sq.swap_lr, fun sq ↦ sq.swap_lr⟩ Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is an RL singular square. -/
def IsRLSingularSquare (e f g h : S) : Prop := ∃ u : S, IsRLSingularSquareWith e f g h u

lemma isRLSingularSquare_def (e f g h : S) :
    IsRLSingularSquare e f g h = ∃ u : S, IsRLSingularSquareWith e f g h u := rfl

theorem isRLSingularSquare_iff {e f g h : S} :
    IsRLSingularSquare e f g h ↔ IsLRSingularSquare f e h g := Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is a UD singular square
singularised by $u \in E(S)$ ($e u = e$, $f u = f$, $u e = g$, $u f = h$). -/
def IsUDSingularSquareWith (e f g h u : S) : Prop :=
  IsIdempotentSquare e f g h ∧ IsIdempotentElem u ∧
    e * u = e ∧ f * u = f ∧ u * e = g ∧ u * f = h

lemma isUDSingularSquareWith_def (e f g h u : S) : IsUDSingularSquareWith e f g h u =
    (IsIdempotentSquare e f g h ∧ IsIdempotentElem u ∧
      e * u = e ∧ f * u = f ∧ u * e = g ∧ u * f = h) := rfl

@[simp, grind =] theorem isUDSingularSquareWith_iff {e f g h u : S} :
    IsUDSingularSquareWith e f g h u ↔ IsIdempotentSquare e f g h ∧ IsIdempotentElem u ∧
      e * u = e ∧ f * u = f ∧ u * e = g ∧ u * f = h := Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is a UD singular square. -/
def IsUDSingularSquare (e f g h : S) : Prop := ∃ u : S, IsUDSingularSquareWith e f g h u

lemma isUDSingularSquare_def (e f g h : S) :
    IsUDSingularSquare e f g h = ∃ u : S, IsUDSingularSquareWith e f g h u := rfl

theorem isUDSingularSquare_iff {e f g h : S} :
    IsUDSingularSquare e f g h ↔ ∃ u : S, IsUDSingularSquareWith e f g h u := Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is a DU singular square
singularised by $u \in E(S)$. -/
def IsDUSingularSquareWith (e f g h u : S) : Prop := IsUDSingularSquareWith g h e f u

lemma isDUSingularSquareWith_def (e f g h u : S) :
    IsDUSingularSquareWith e f g h u = IsUDSingularSquareWith g h e f u := rfl

@[simp, grind =] theorem isDUSingularSquareWith_iff {e f g h u : S} :
    IsDUSingularSquareWith e f g h u ↔ IsIdempotentSquare e f g h ∧ IsIdempotentElem u ∧
      g * u = g ∧ h * u = h ∧ u * g = e ∧ u * h = f := by
  simp only [IsDUSingularSquareWith, isUDSingularSquareWith_iff]
  exact and_congr ⟨fun sq ↦ sq.swap_ud, fun sq ↦ sq.swap_ud⟩ Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is a DU singular square. -/
def IsDUSingularSquare (e f g h : S) : Prop := ∃ u : S, IsDUSingularSquareWith e f g h u

lemma isDUSingularSquare_def (e f g h : S) :
    IsDUSingularSquare e f g h = ∃ u : S, IsDUSingularSquareWith e f g h u := rfl

theorem isDUSingularSquare_iff {e f g h : S} :
    IsDUSingularSquare e f g h ↔ IsUDSingularSquare g h e f := Iff.rfl

/-- Predicate that $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ is a *singular square* (either
LR-, RL-, UD-, or DU-singular). -/
def IsSingularSquare (e f g h : S) : Prop :=
  IsLRSingularSquare e f g h ∨ IsRLSingularSquare e f g h ∨
    IsUDSingularSquare e f g h ∨ IsDUSingularSquare e f g h

lemma isSingularSquare_def (e f g h : S) : IsSingularSquare e f g h =
    (IsLRSingularSquare e f g h ∨ IsRLSingularSquare e f g h ∨
      IsUDSingularSquare e f g h ∨ IsDUSingularSquare e f g h) := rfl

@[simp, grind =] theorem isSingularSquare_iff {e f g h : S} : IsSingularSquare e f g h ↔
    IsLRSingularSquare e f g h ∨ IsRLSingularSquare e f g h ∨
      IsUDSingularSquare e f g h ∨ IsDUSingularSquare e f g h := Iff.rfl

/-- Any singular square is an idempotent square. -/
theorem IsSingularSquare.isIdempotentSquare {e f g h : S} (hsq : IsSingularSquare e f g h) :
    IsIdempotentSquare e f g h := by
  rcases hsq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    [exact h.1; exact h.1.swap_lr; exact h.1; exact h.1.swap_ud]

/-- Horizontal reflection symmetry of `Semigroup.IsSingularSquare`. -/
theorem IsSingularSquare.swap_lr {e f g h : S} (hsq : IsSingularSquare e f g h) :
    IsSingularSquare f e h g := by
  rcases hsq with h1 | h2 | ⟨u, h3⟩ | ⟨u, h4⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inl ⟨u, h3.1.swap_lr, h3.2.1, h3.2.2.2.1, h3.2.2.1,
      h3.2.2.2.2.2, h3.2.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, h4.1.swap_lr, h4.2.1, h4.2.2.2.1, h4.2.2.1,
      h4.2.2.2.2.2, h4.2.2.2.2.1⟩))

/-- Vertical reflection symmetry of `Semigroup.IsSingularSquare`. -/
theorem IsSingularSquare.swap_ud {e f g h : S} (hsq : IsSingularSquare e f g h) :
    IsSingularSquare g h e f := by
  rcases hsq with ⟨u, h1⟩ | ⟨u, h2⟩ | h3 | h4
  · exact Or.inl ⟨u, h1.1.swap_ud, h1.2.1, h1.2.2.2.1, h1.2.2.1,
      h1.2.2.2.2.2, h1.2.2.2.2.1⟩
  · exact Or.inr (Or.inl ⟨u, h2.1.swap_ud, h2.2.1, h2.2.2.2.1, h2.2.2.1,
      h2.2.2.2.2.2, h2.2.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

/-- **LR singular square absorption equations**: if $u$ LR-singularises
$\begin{pmatrix} e & f \\ g & h \end{pmatrix}$, then $u f = f = f u$ and $u h = h = h u$. -/
theorem IsLRSingularSquareWith.mul_right_eq {e f g h u : S}
    (hsq : IsLRSingularSquareWith e f g h u) :
    u * f = f ∧ f * u = f ∧ u * h = h ∧ h * u = h := by
  rcases hsq with ⟨_, hu, hue, hug, heu, hgu⟩
  exact ⟨by rw [← heu, ← mul_assoc, hue], by rw [← heu, mul_assoc, hu.eq],
    by rw [← hgu, ← mul_assoc, hug], by rw [← hgu, mul_assoc, hu.eq]⟩

/-- **LR singular square natural order**: if $u$ LR-singularises
$\begin{pmatrix} e & f \\ g & h \end{pmatrix}$, then $f \le u$ and $h \le u$ in
`Semigroup.IdempotentPoset S`. -/
theorem IsLRSingularSquareWith.le_idempotentPoset {e f g h u : S}
    (hsq : IsLRSingularSquareWith e f g h u) :
    (⟨f, hsq.1.2.1⟩ : IdempotentPoset S) ≤ ⟨u, hsq.2.1⟩ ∧
      (⟨h, hsq.1.2.2.2.1⟩ : IdempotentPoset S) ≤ ⟨u, hsq.2.1⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := hsq.mul_right_eq
  exact ⟨⟨h2, h1⟩, ⟨h4, h3⟩⟩

/-- **RL singular square absorption equations**: if $u$ RL-singularises
$\begin{pmatrix} e & f \\ g & h \end{pmatrix}$, then $u e = e = e u$ and $u g = g = g u$. -/
theorem IsRLSingularSquareWith.mul_left_eq {e f g h u : S}
    (hsq : IsRLSingularSquareWith e f g h u) :
    u * e = e ∧ e * u = e ∧ u * g = g ∧ g * u = g :=
  IsLRSingularSquareWith.mul_right_eq hsq

/-- Given an idempotent square $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ and $u \in S$
satisfying $u e = e$ and $u g = g$, the conditions $e u = f$ and $g u = h$ are equivalent. -/
theorem IsIdempotentSquare.lr_mul_eq_iff_of_mul_left {e f g h u : S}
    (sq : IsIdempotentSquare e f g h) (hue : u * e = e) (hug : u * g = g) :
    e * u = f ↔ g * u = h := by
  have haux : ∀ {a b c d : S}, IsIdempotentSquare a b c d →
      u * a = a → u * c = c → a * u = b → c * u = d := by
    intro a b c d ⟨ha, _, hc, hd, _, hRcd, hLac, hLbd⟩ hua huc hab
    have hcu : IsIdempotentElem (c * u) := by
      rw [IsIdempotentElem, mul_assoc c u (c * u), ← mul_assoc u c u, huc, ← mul_assoc, hc.eq]
    have hR : GreenR (c * u) c := ⟨⟨u, (WithOne.coe_mul c u).symm⟩,
      ⟨c, by rw [← WithOne.coe_mul, mul_assoc, huc, hc.eq]⟩⟩
    have hL : GreenL (c * u) b := ⟨⟨c * u, (WithOne.coe_mul (c * u) b).symm.trans
        (congrArg _ (by rw [← hab, mul_assoc c u, ← mul_assoc u a u, hua, ← mul_assoc,
          ha.mul_eq_left_of_greenLLE hLac.2]))⟩,
      ⟨b, (WithOne.coe_mul b (c * u)).symm.trans (congrArg _ (by
        rw [← hab, mul_assoc a u, ← mul_assoc u c u, huc, ← mul_assoc,
          hc.mul_eq_left_of_greenLLE hLac.1, hab]))⟩⟩
    exact eq_of_mem_greenHClass_of_isIdempotentElem hd ⟨hL.trans hLbd, hR.trans hRcd⟩ hcu
  exact ⟨haux sq hue hug, haux sq.swap_ud hug hue⟩

/-- If $e, g, u \in E(S)$ satisfy $e \mathrel{\mathcal{L}} g$, $u e = e$, and $u g = g$, then
$\begin{pmatrix} e & e u \\ g & g u \end{pmatrix}$ is an LR singular square singularised by $u$. -/
theorem isLRSingularSquareWith_of_greenL {e g u : S} (he : IsIdempotentElem e)
    (hg : IsIdempotentElem g) (hu : IsIdempotentElem u) (hLeg : GreenL e g)
    (hue : u * e = e) (hug : u * g = g) : IsLRSingularSquareWith e (e * u) g (g * u) u :=
  ⟨⟨he, by rw [IsIdempotentElem, mul_assoc e u (e * u), ← mul_assoc u e u, hue,
      ← mul_assoc, he.eq],
    hg, by rw [IsIdempotentElem, mul_assoc g u (g * u), ← mul_assoc u g u, hug,
      ← mul_assoc, hg.eq],
    ⟨⟨e, by rw [← WithOne.coe_mul, mul_assoc, hue, he.eq]⟩,
      ⟨u, (WithOne.coe_mul e u).symm⟩⟩,
    ⟨⟨g, by rw [← WithOne.coe_mul, mul_assoc, hug, hg.eq]⟩,
      ⟨u, (WithOne.coe_mul g u).symm⟩⟩,
    hLeg, hLeg.mul_right u⟩, hu, hue, hug, rfl, rfl⟩

/-- `MulOpposite` duality between `IsUDSingularSquareWith` and `IsLRSingularSquareWith`. -/
@[grind =] theorem isUDSingularSquareWith_op_iff {e f g h u : S} :
    IsUDSingularSquareWith (MulOpposite.op e) (MulOpposite.op g)
      (MulOpposite.op f) (MulOpposite.op h) (MulOpposite.op u) ↔
      IsLRSingularSquareWith e f g h u := by
  simp only [isUDSingularSquareWith_iff, isLRSingularSquareWith_iff, isIdempotentSquare_op_iff,
    IsIdempotentElem, ← MulOpposite.op_mul, MulOpposite.op_inj]

/-- `MulOpposite` duality between `IsLRSingularSquareWith` and `IsUDSingularSquareWith`. -/
@[grind =] theorem isLRSingularSquareWith_op_iff {e f g h u : S} :
    IsLRSingularSquareWith (MulOpposite.op e) (MulOpposite.op g)
      (MulOpposite.op f) (MulOpposite.op h) (MulOpposite.op u) ↔
      IsUDSingularSquareWith e f g h u := by
  simp only [isLRSingularSquareWith_iff, isUDSingularSquareWith_iff, isIdempotentSquare_op_iff,
    IsIdempotentElem, ← MulOpposite.op_mul, MulOpposite.op_inj]

@[grind =] theorem isUDSingularSquare_op_iff {e f g h : S} :
    IsUDSingularSquare (MulOpposite.op e) (MulOpposite.op g)
      (MulOpposite.op f) (MulOpposite.op h) ↔ IsLRSingularSquare e f g h :=
  exists_op_iff fun _ ↦ isUDSingularSquareWith_op_iff

@[grind =] theorem isLRSingularSquare_op_iff {e f g h : S} :
    IsLRSingularSquare (MulOpposite.op e) (MulOpposite.op g)
      (MulOpposite.op f) (MulOpposite.op h) ↔ IsUDSingularSquare e f g h :=
  exists_op_iff fun _ ↦ isLRSingularSquareWith_op_iff

@[grind =] theorem isDUSingularSquare_op_iff {e f g h : S} :
    IsDUSingularSquare (MulOpposite.op e) (MulOpposite.op g)
      (MulOpposite.op f) (MulOpposite.op h) ↔
      IsRLSingularSquare e f g h := isUDSingularSquare_op_iff

@[grind =] theorem isRLSingularSquare_op_iff {e f g h : S} :
    IsRLSingularSquare (MulOpposite.op e) (MulOpposite.op g)
      (MulOpposite.op f) (MulOpposite.op h) ↔
      IsDUSingularSquare e f g h := isLRSingularSquare_op_iff

/-- `MulOpposite` invariance of `Semigroup.IsSingularSquare` (transposing corners $f, g$). -/
@[grind =] theorem isSingularSquare_op_iff {e f g h : S} :
    IsSingularSquare (MulOpposite.op e) (MulOpposite.op g)
      (MulOpposite.op f) (MulOpposite.op h) ↔ IsSingularSquare e f g h := by
  rw [isSingularSquare_iff, isSingularSquare_iff, isLRSingularSquare_op_iff,
    isRLSingularSquare_op_iff, isUDSingularSquare_op_iff, isDUSingularSquare_op_iff]
  tauto

/-- **UD singular square absorption equations**: if $u$ UD-singularises
$\begin{pmatrix} e & f \\ g & h \end{pmatrix}$, then $g u = g = u g$ and $h u = h = u h$. -/
theorem IsUDSingularSquareWith.mul_bottom_eq {e f g h u : S}
    (hsq : IsUDSingularSquareWith e f g h u) :
    g * u = g ∧ u * g = g ∧ h * u = h ∧ u * h = h := by
  obtain ⟨h1, h2, h3, h4⟩ := (isLRSingularSquareWith_op_iff.mpr hsq).mul_right_eq
  exact ⟨congrArg MulOpposite.unop h1, congrArg MulOpposite.unop h2,
    congrArg MulOpposite.unop h3, congrArg MulOpposite.unop h4⟩

/-- **UD singular square natural order**: if $u$ UD-singularises
$\begin{pmatrix} e & f \\ g & h \end{pmatrix}$, then $g \le u$ and $h \le u$ in
`Semigroup.IdempotentPoset S`. -/
theorem IsUDSingularSquareWith.le_idempotentPoset {e f g h u : S}
    (hsq : IsUDSingularSquareWith e f g h u) :
    (⟨g, hsq.1.2.2.1⟩ : IdempotentPoset S) ≤ ⟨u, hsq.2.1⟩ ∧
      (⟨h, hsq.1.2.2.2.1⟩ : IdempotentPoset S) ≤ ⟨u, hsq.2.1⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := hsq.mul_bottom_eq
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- **DU singular square absorption equations**: if $u$ DU-singularises
$\begin{pmatrix} e & f \\ g & h \end{pmatrix}$, then $e u = e = u e$ and $f u = f = u f$. -/
theorem IsDUSingularSquareWith.mul_top_eq {e f g h u : S}
    (hsq : IsDUSingularSquareWith e f g h u) :
    e * u = e ∧ u * e = e ∧ f * u = f ∧ u * f = f :=
  IsUDSingularSquareWith.mul_bottom_eq hsq

/-- Given an idempotent square $\begin{pmatrix} e & f \\ g & h \end{pmatrix}$ and $u \in S$
satisfying $e u = e$ and $f u = f$, the conditions $u e = g$ and $u f = h$ are equivalent. -/
theorem IsIdempotentSquare.ud_mul_eq_iff_of_mul_right {e f g h u : S}
    (sq : IsIdempotentSquare e f g h) (heu : e * u = e) (hfu : f * u = f) :
    u * e = g ↔ u * f = h := by
  have hop := (isIdempotentSquare_op_iff.mpr sq).lr_mul_eq_iff_of_mul_left
    (by rw [← MulOpposite.op_mul, heu]) (by rw [← MulOpposite.op_mul, hfu])
  simpa only [← MulOpposite.op_mul, MulOpposite.op_inj] using hop

/-- If $e, f, u \in E(S)$ satisfy $e \mathrel{\mathcal{R}} f$, $e u = e$, and $f u = f$, then
$\begin{pmatrix} e & f \\ u e & u f \end{pmatrix}$ is a UD singular square singularised by $u$. -/
theorem isUDSingularSquareWith_of_greenR {e f u : S} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hu : IsIdempotentElem u) (hRef : GreenR e f)
    (heu : e * u = e) (hfu : f * u = f) : IsUDSingularSquareWith e f (u * e) (u * f) u := by
  have hop := isLRSingularSquareWith_of_greenL
    (by rw [IsIdempotentElem, ← MulOpposite.op_mul, he.eq])
    (by rw [IsIdempotentElem, ← MulOpposite.op_mul, hf.eq])
    (by rw [IsIdempotentElem, ← MulOpposite.op_mul, hu.eq]) (greenL_op_iff_greenR.mpr hRef)
    (by rw [← MulOpposite.op_mul, heu]) (by rw [← MulOpposite.op_mul, hfu])
  exact ⟨isIdempotentSquare_op_iff.mp (by simpa only [← MulOpposite.op_mul] using hop.1), hu,
    heu, hfu, rfl, rfl⟩

/-- Every singular square in a rectangular band is degenerate. -/
theorem IsRectangularBand.eq_of_isSingularSquare {e f g h : S} (hRB : IsRectangularBand S)
    (hsq : IsSingularSquare e f g h) : e = f ∨ e = g := by
  have hLR : ∀ {a b c d u : S}, IsLRSingularSquareWith a b c d u → a = c := by
    rintro a b c d u ⟨⟨_, _, hc, _, _, _, hLac, _⟩, _, hua, huc, _, _⟩
    calc a = (u * a) * c := by rw [hua, hc.mul_eq_left_of_greenLLE hLac.1]
      _ = c := by rw [hRB.mul_middle u a c, huc]
  have hUD : ∀ {a b c d u : S}, IsUDSingularSquareWith a b c d u → a = b := by
    rintro a b c d u ⟨⟨ha, _, _, _, hRab, _, _, _⟩, _, hau, hbu, _, _⟩
    calc a = a * u := hau.symm
      _ = (a * b) * u := (hRB.mul_middle a b u).symm
      _ = b := by rw [ha.mul_eq_right_of_greenRLE hRab.2, hbu]
  rcases hsq with ⟨u, h1⟩ | ⟨u, h2⟩ | ⟨u, h3⟩ | ⟨u, h4⟩
  · exact Or.inr (hLR h1)
  · exact Or.inr (h2.1.swap_lr.eq_left_iff_eq_right.mpr (hLR h2))
  · exact Or.inl (hUD h3)
  · exact Or.inl (h4.1.swap_ud.eq_top_iff_eq_bottom.mpr (hUD h4))

end SingularSquares
end Semigroup

/-! ### 3. `MulEquiv` Invariance -/

namespace MulEquiv
section SandwichAndSquareEquiv
open Semigroup
variable {S T : Type*} [Semigroup S] [Semigroup T] (φ : S ≃* T)

private lemma exists_equiv_iff {P : T → Prop} {Q : S → Prop} (h : ∀ u : S, P (φ u) ↔ Q u) :
    (∃ v, P v) ↔ (∃ u, Q u) :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨φ.symm v, (h (φ.symm v)).mp ((φ.apply_symm_apply v).symm ▸ hv)⟩,
   fun ⟨u, hu⟩ ↦ ⟨φ u, (h u).mpr hu⟩⟩

@[grind =] theorem mem_sandwichSet_iff {e f h : S} :
    φ h ∈ sandwichSet (φ e) (φ f) ↔ h ∈ sandwichSet e f := by
  simp only [Semigroup.mem_sandwichSet_iff, IsIdempotentElem, ← map_mul, φ.injective.eq_iff]

theorem isRegularBiorderedSet_iff (φ : S ≃* T) :
    IsRegularBiorderedSet T ↔ IsRegularBiorderedSet S := by
  refine ⟨fun hT e f he hf ↦ ?_, fun hS e f he hf ↦ ?_⟩
  · have hφ := hT (e := φ e) (f := φ f)
      (by rw [IsIdempotentElem, ← map_mul, he.eq])
      (by rw [IsIdempotentElem, ← map_mul, hf.eq])
    exact (exists_equiv_iff φ fun _ ↦ φ.mem_sandwichSet_iff).mp hφ
  · obtain ⟨w, hw⟩ := hS (e := φ.symm e) (f := φ.symm f)
      (by rw [IsIdempotentElem, ← map_mul, he.eq])
      (by rw [IsIdempotentElem, ← map_mul, hf.eq])
    exact ⟨φ w, by simpa only [φ.apply_symm_apply] using φ.mem_sandwichSet_iff.mpr hw⟩

@[grind =] theorem isIdempotentSquare_iff {e f g h : S} :
    IsIdempotentSquare (φ e) (φ f) (φ g) (φ h) ↔ IsIdempotentSquare e f g h := by
  simp only [Semigroup.isIdempotentSquare_iff, IsIdempotentElem, ← map_mul, φ.injective.eq_iff,
    φ.greenR_iff, φ.greenL_iff]

@[grind =] theorem isLRSingularSquareWith_iff {e f g h u : S} :
    IsLRSingularSquareWith (φ e) (φ f) (φ g) (φ h) (φ u) ↔
      IsLRSingularSquareWith e f g h u := by
  simp only [Semigroup.isLRSingularSquareWith_iff, φ.isIdempotentSquare_iff, IsIdempotentElem,
    ← map_mul, φ.injective.eq_iff]

@[grind =] theorem isLRSingularSquare_iff {e f g h : S} :
    IsLRSingularSquare (φ e) (φ f) (φ g) (φ h) ↔ IsLRSingularSquare e f g h :=
  exists_equiv_iff φ fun _ ↦ φ.isLRSingularSquareWith_iff

@[grind =] theorem isRLSingularSquare_iff {e f g h : S} :
    IsRLSingularSquare (φ e) (φ f) (φ g) (φ h) ↔ IsRLSingularSquare e f g h :=
  φ.isLRSingularSquare_iff

@[grind =] theorem isUDSingularSquareWith_iff {e f g h u : S} :
    IsUDSingularSquareWith (φ e) (φ f) (φ g) (φ h) (φ u) ↔
      IsUDSingularSquareWith e f g h u := by
  simp only [Semigroup.isUDSingularSquareWith_iff, φ.isIdempotentSquare_iff, IsIdempotentElem,
    ← map_mul, φ.injective.eq_iff]

@[grind =] theorem isUDSingularSquare_iff {e f g h : S} :
    IsUDSingularSquare (φ e) (φ f) (φ g) (φ h) ↔ IsUDSingularSquare e f g h :=
  exists_equiv_iff φ fun _ ↦ φ.isUDSingularSquareWith_iff

@[grind =] theorem isDUSingularSquare_iff {e f g h : S} :
    IsDUSingularSquare (φ e) (φ f) (φ g) (φ h) ↔ IsDUSingularSquare e f g h :=
  φ.isUDSingularSquare_iff

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsSingularSquare`. -/
@[grind =] theorem isSingularSquare_iff {e f g h : S} :
    IsSingularSquare (φ e) (φ f) (φ g) (φ h) ↔ IsSingularSquare e f g h := by
  simp only [Semigroup.isSingularSquare_iff, φ.isLRSingularSquare_iff,
    φ.isRLSingularSquare_iff, φ.isUDSingularSquare_iff, φ.isDUSingularSquare_iff]

end SandwichAndSquareEquiv
end MulEquiv

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

namespace Semigroup
section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness on the $2 \times 2$ rectangular band
`LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)`: regular biordered set, separation of
`IsBasicPair` and non-`IsBasicPair`, and a non-degenerate non-singular idempotent square. -/
theorem rectangularBand_fin2_singularSquare_witnesses :
    let B := LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)
    let e : B := (⟨0⟩, ⟨0⟩); let f : B := (⟨0⟩, ⟨1⟩)
    let g : B := (⟨1⟩, ⟨0⟩); let h : B := (⟨1⟩, ⟨1⟩)
    Nontrivial B ∧ IsRegularBiorderedSet B ∧
      (∃ (e' f' h' : IdempotentPoset B), e'.val = e ∧ f'.val = f ∧ h'.val = h ∧
        IsBasicPair e' f' ∧ ¬ IsBasicPair e' h') ∧
      e ≠ f ∧ e ≠ g ∧ g ≠ h ∧ f ≠ h ∧
      IsIdempotentSquare e f g h ∧ ¬ IsSingularSquare e f g h := by
  let B := LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)
  let e : B := (⟨0⟩, ⟨0⟩); let f : B := (⟨0⟩, ⟨1⟩)
  let g : B := (⟨1⟩, ⟨0⟩); let h : B := (⟨1⟩, ⟨1⟩)
  have hRB : IsRectangularBand B := isRectangularBand_prod
    (LeftZeroSemigroup.isLeftZeroSemigroup (Fin 2))
    (RightZeroSemigroup.isRightZeroSemigroup (Fin 2))
  have hReg : IsRegular B := fun x ↦ ⟨x, by rw [isInnerInverse_iff, hRB x x]⟩
  have mkR : ∀ {a b : B}, b * a = a → a * b = b → GreenR a b := fun {a b} h1 h2 ↦
    ⟨⟨a, by rw [← WithOne.coe_mul, h1]⟩, ⟨b, by rw [← WithOne.coe_mul, h2]⟩⟩
  have mkL : ∀ {a b : B}, a * b = a → b * a = b → GreenL a b := fun {a b} h1 h2 ↦
    ⟨⟨a, by rw [← WithOne.coe_mul, h1]⟩, ⟨b, by rw [← WithOne.coe_mul, h2]⟩⟩
  let e' : IdempotentPoset B := ⟨e, hRB.isBand e⟩
  let f' : IdempotentPoset B := ⟨f, hRB.isBand f⟩
  let h' : IdempotentPoset B := ⟨h, hRB.isBand h⟩
  have hbp : IsBasicPair e' f' := Or.inr (Or.inl (by rw [biorderR_iff]; rfl))
  have hnot : ¬ IsBasicPair e' h' := by
    rw [isBasicPair_iff, biorderL_iff, biorderR_iff, biorderL_iff, biorderR_iff]
    rintro (h1 | h1 | h1 | h1) <;>
      · have hp := congrArg (fun p : B ↦ (p.1.val, p.2.val)) h1
        dsimp only [e', h', e, h] at hp
        exact absurd hp (by decide)
  have hsq : IsIdempotentSquare e f g h :=
    ⟨hRB.isBand e, hRB.isBand f, hRB.isBand g, hRB.isBand h,
      mkR rfl rfl, mkR rfl rfl, mkL rfl rfl, mkL rfl rfl⟩
  refine ⟨inferInstance, hReg.isRegularBiorderedSet, ⟨e', f', h', rfl, rfl, rfl, hbp, hnot⟩,
    by decide, by decide, by decide, by decide, hsq, fun hs ↦ ?_⟩
  rcases hRB.eq_of_isSingularSquare hs with hef | heg <;> exact absurd ‹_› (by decide)

/-- Positive `[Nontrivial]` witness: `Function.End (Fin 4)` admits a non-degenerate LR singular
square (hence also RL-, UD-, and DU-singular squares via symmetry and `MulOpposite`). -/
theorem endFin4_nontrivial_singularSquare_witnesses :
    Nontrivial (Function.End (Fin 4)) ∧
      ∃ e f g h u : Function.End (Fin 4), e ≠ f ∧ e ≠ g ∧ g ≠ h ∧ f ≠ h ∧
        IsLRSingularSquareWith e f g h u ∧ IsSingularSquare e f g h := by
  let u : Function.End (Fin 4) := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0
  let e : Function.End (Fin 4) := fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1
  let f : Function.End (Fin 4) := fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0
  let g : Function.End (Fin 4) := fun | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 1
  let h : Function.End (Fin 4) := fun | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 2
  have mkR : ∀ {α β : Function.End (Fin 4)}, β * α = α → α * β = β → GreenR α β :=
    fun {α β} h1 h2 ↦ ⟨⟨α, (WithOne.coe_mul β α).symm.trans (congrArg _ h1)⟩,
      ⟨β, (WithOne.coe_mul α β).symm.trans (congrArg _ h2)⟩⟩
  have mkL : ∀ {α β : Function.End (Fin 4)}, α * β = α → β * α = β → GreenL α β :=
    fun {α β} h1 h2 ↦ ⟨⟨α, (WithOne.coe_mul α β).symm.trans (congrArg _ h1)⟩,
      ⟨β, (WithOne.coe_mul β α).symm.trans (congrArg _ h2)⟩⟩
  have hLR : IsLRSingularSquareWith e f g h u := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | exact funext (by decide) | exact mkR (funext (by decide)) (funext (by decide)) |
        exact mkL (funext (by decide)) (funext (by decide))
  exact ⟨⟨⟨id, fun _ ↦ 0, fun hh ↦ absurd (congrFun hh 1) (by decide)⟩⟩,
    e, f, g, h, u, fun hh ↦ absurd (congrFun hh 3) (by decide),
    fun hh ↦ absurd (congrFun hh 0) (by decide), fun hh ↦ absurd (congrFun hh 3) (by decide),
    fun hh ↦ absurd (congrFun hh 0) (by decide), hLR, Or.inl ⟨u, hLR⟩⟩

/-- Negative `[Nontrivial]` witness: `Matrix (Fin 2) (Fin 2) ℤ` has an empty sandwich set, so it
does not have a regular biordered set. -/
theorem not_isRegularBiorderedSet_matrixFin2Int :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) ∧
      ¬ IsRegularBiorderedSet (Matrix (Fin 2) (Fin 2) ℤ) := by
  have hsum2 : ∀ φ : Fin 2 → ℤ, (∑ i : Fin 2, φ i) = φ 0 + φ 1 := fun φ ↦ by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from by decide, Finset.sum_pair (by decide)]
  let e : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let f : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 4 else 2) else (if j = 0 then -6 else -3)
  have he : IsIdempotentElem e := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply, hsum2]
  have hf : IsIdempotentElem f := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, Matrix.mul_apply, hsum2]
  refine ⟨inferInstance, fun hReg ↦ ?_⟩
  obtain ⟨h, hh⟩ := hReg he hf
  have hInv := (isSemigroupInverse_iff.mp (isSemigroupInverse_of_mem_sandwichSet he hf hh)).1
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hInv
  simp only [Matrix.mul_apply, hsum2, e, f, Matrix.of_apply, Fin.isValue] at h01
  dsimp at h01
  omega

end NontrivialWitnesses
end Semigroup
