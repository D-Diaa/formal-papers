module

public import PaperLib.Analysis.MatrixWeight.CarlesonTree

import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Culiuc--Treil Matrix-Weighted Carleson Embedding Theorem

Proves the Culiuc--Treil matrix-weighted Carleson embedding theorem over both the full-line dyadic
lattice `MeasureTheory.DyadicInterval` ($\mathcal{D}(\mathbb{R})$) and the unit-interval dyadic
lattice `MeasureTheory.UnitDyadic` ($\mathcal{D}([0, 1))$):

For any matrix weight $W$ and any sequence $(A_I)$ of positive-semidefinite (in particular,
positive-definite) $d \times d$ matrices, the Carleson testing condition
\[
  \frac{1}{|K|} \sum_{I \subseteq K} \langle W \rangle_I A_I \langle W \rangle_I
    \le c_1 \langle W \rangle_K
\]
is equivalent to the $L^2_W \to \ell^2$ Carleson embedding
\[
  \sum_I \|A_I^{1/2} \langle W f \rangle_I\|^2 \le c_2 \|f\|_{L^2_W}^2,
\]
with best-constant comparison $c_{(\mathrm{i})} \le c_{(\mathrm{ii})} \le C(d)\,c_{(\mathrm{i})}$
where $C(d) = \max(1, 4 e^2 d^2) > 0$ depends only on the dimension $d$ (and where the infima over
$c > 0$ and $c \ge 0$ coincide whenever the testing/embedding condition holds).

## Main declarations

* `MeasureTheory.HasMatrixCarlesonTestingFull`, `MeasureTheory.IsMatrixCarlesonTestingFull`,
  `MeasureTheory.HasMatrixCarlesonEmbeddingFull`, `MeasureTheory.IsMatrixCarlesonEmbeddingFull`,
  `MeasureTheory.matrixCarlesonTestingConstFull`,
  `MeasureTheory.matrixCarlesonEmbeddingConstFull`: full-line matrix Carleson testing/embedding
  predicates and guarded best constants.
* `MeasureTheory.HasMatrixCarlesonTestingOn`, `MeasureTheory.IsMatrixCarlesonTestingOn`,
  `MeasureTheory.HasMatrixCarlesonEmbeddingOn`, `MeasureTheory.IsMatrixCarlesonEmbeddingOn`,
  `MeasureTheory.matrixCarlesonTestingConstOn`,
  `MeasureTheory.matrixCarlesonEmbeddingConstOn`: unit-interval `[0, 1)` counterparts.
* `MeasureTheory.matrixCarlesonEmbeddingFull_iff_testing`,
  `MeasureTheory.matrixCarlesonFull_bestConst_bounds`,
  `MeasureTheory.matrixCarlesonEmbeddingOn_iff_testing`,
  `MeasureTheory.matrixCarlesonOn_bestConst_bounds`: Culiuc--Treil equivalence and best-constant
  estimates on $\mathcal{D}(\mathbb{R})$ and $\mathcal{D}([0, 1))$.
* `MeasureTheory.csInf_pos_eq_matrixCarlesonTestingConstFull`,
  `MeasureTheory.csInf_pos_eq_matrixCarlesonEmbeddingConstFull`,
  `MeasureTheory.csInf_pos_eq_matrixCarlesonTestingConstOn`,
  `MeasureTheory.csInf_pos_eq_matrixCarlesonEmbeddingConstOn`: agreement of `sInf {c > 0 | ...}`
  and `sInf {c ≥ 0 | ...}` whenever a positive constant exists.
* `MeasureTheory.matrixCarlesonEmbedding_fin_two_witness`,
  `MeasureTheory.matrixCarlesonEmbedding_noncommuting_fin_two_witness`: nontrivial `Fin 2`
  positive-definite witnesses (including a genuinely non-commuting $2 \times 2$ matrix weight and
  non-scalar Carleson sequence) and sharpness checks.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  NNReal RealInnerProductSpace

namespace MeasureTheory

section CarlesonEmbedding

variable {d : ℕ}

private lemma smul_le_smul_of_nonneg {A B : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : A ≤ B) : c • A ≤ c • B :=
  Matrix.le_iff.mpr (smul_sub c B A ▸ (Matrix.le_iff.mp h).smul hc)

private lemma smul_le_smul_of_posSemidef {M : Matrix (Fin d) (Fin d) ℝ}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hM : M.PosSemidef) : c₁ • M ≤ c₂ • M :=
  Matrix.le_iff.mpr (sub_smul c₂ c₁ M ▸ hM.smul (sub_nonneg.mpr hc))

/-- Full-line matrix Carleson testing condition on $\mathcal{D}(\mathbb{R})$ with constant $c$:
for every $K \in \mathcal{D}(\mathbb{R})$, the series
$\sum_{I \subseteq K} \langle W \rangle_I A_I \langle W \rangle_I$ is summable and bounded in
Loewner order by $c |K| \langle W \rangle_K$. -/
def HasMatrixCarlesonTestingFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : Prop :=
  ∀ K : DyadicInterval,
    Summable (fun I : {I : DyadicInterval // I.toSet ⊆ K.toSet} ↦
      (⨍ x in I.1.toSet, W x ∂volume) * A I.1 * (⨍ x in I.1.toSet, W x ∂volume)) ∧
    K.length⁻¹ • ∑' I : {I : DyadicInterval // I.toSet ⊆ K.toSet},
      (⨍ x in I.1.toSet, W x ∂volume) * A I.1 * (⨍ x in I.1.toSet, W x ∂volume) ≤
      c • ⨍ x in K.toSet, W x ∂volume

@[simp, grind =] theorem hasMatrixCarlesonTestingFull_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} :
    HasMatrixCarlesonTestingFull W A c ↔
      ∀ K : DyadicInterval,
        Summable (fun I : {I : DyadicInterval // I.toSet ⊆ K.toSet} ↦
          (⨍ x in I.1.toSet, W x ∂volume) * A I.1 * (⨍ x in I.1.toSet, W x ∂volume)) ∧
        K.length⁻¹ • ∑' I : {I : DyadicInterval // I.toSet ⊆ K.toSet},
          (⨍ x in I.1.toSet, W x ∂volume) * A I.1 * (⨍ x in I.1.toSet, W x ∂volume) ≤
          c • ⨍ x in K.toSet, W x ∂volume := Iff.rfl

/-- Existence of a positive full-line matrix Carleson testing constant $c > 0$. -/
def IsMatrixCarlesonTestingFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ HasMatrixCarlesonTestingFull W A c

@[simp, grind =] theorem isMatrixCarlesonTestingFull_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixCarlesonTestingFull W A ↔
      ∃ c : ℝ, 0 < c ∧ HasMatrixCarlesonTestingFull W A c := Iff.rfl

/-- Full-line matrix Carleson $L^2_W(\mathbb{R}^d) \to \ell^2(\mathcal{D}(\mathbb{R}))$ embedding
with constant $c$:
$\sum_{I \in \mathcal{D}(\mathbb{R})} \|A_I^{1/2} \langle W f \rangle_I\|^2 \le c \|f\|_{L^2_W}^2$
for all $f \in L^2_W(\mathbb{R}^d)$. -/
def HasMatrixCarlesonEmbeddingFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : Prop :=
  ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2 W f →
    ∑' I : DyadicInterval, ENNReal.ofReal
      (‖(CFC.sqrt (A I)).toEuclideanLin
        (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2) ≤
      ENNReal.ofReal c * matrixWeightedL2ENormSq W f

@[simp, grind =] theorem hasMatrixCarlesonEmbeddingFull_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} :
    HasMatrixCarlesonEmbeddingFull W A c ↔
      ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2 W f →
        ∑' I : DyadicInterval, ENNReal.ofReal
          (‖(CFC.sqrt (A I)).toEuclideanLin
            (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2) ≤
          ENNReal.ofReal c * matrixWeightedL2ENormSq W f := Iff.rfl

/-- Existence of a positive full-line matrix Carleson embedding constant $c > 0$. -/
def IsMatrixCarlesonEmbeddingFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ HasMatrixCarlesonEmbeddingFull W A c

@[simp, grind =] theorem isMatrixCarlesonEmbeddingFull_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixCarlesonEmbeddingFull W A ↔
      ∃ c : ℝ, 0 < c ∧ HasMatrixCarlesonEmbeddingFull W A c := Iff.rfl

/-- Best (infimum) nonnegative constant $c_{(\mathrm{i})}$ in `HasMatrixCarlesonTestingFull`. -/
noncomputable def matrixCarlesonTestingConstFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonTestingFull W A c}

theorem matrixCarlesonTestingConstFull_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) :
    matrixCarlesonTestingConstFull W A =
      sInf {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonTestingFull W A c} := rfl

/-- Best (infimum) nonnegative constant $c_{(\mathrm{ii})}$ in `HasMatrixCarlesonEmbeddingFull`. -/
noncomputable def matrixCarlesonEmbeddingConstFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonEmbeddingFull W A c}

theorem matrixCarlesonEmbeddingConstFull_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ) :
    matrixCarlesonEmbeddingConstFull W A =
      sInf {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonEmbeddingFull W A c} := rfl

/-- Unit-interval matrix Carleson testing condition on $\mathcal{D}([0, 1))$ with constant $c$. -/
def HasMatrixCarlesonTestingOn (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : Prop :=
  ∀ K : UnitDyadic,
    Summable (fun I : {I : UnitDyadic // I.toSet ⊆ K.toSet} ↦
      (⨍ x in I.1.toSet, W x ∂volume) * A I.1 * (⨍ x in I.1.toSet, W x ∂volume)) ∧
    K.length⁻¹ • ∑' I : {I : UnitDyadic // I.toSet ⊆ K.toSet},
      (⨍ x in I.1.toSet, W x ∂volume) * A I.1 * (⨍ x in I.1.toSet, W x ∂volume) ≤
      c • ⨍ x in K.toSet, W x ∂volume

@[simp, grind =] theorem hasMatrixCarlesonTestingOn_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} :
    HasMatrixCarlesonTestingOn W A c ↔
      ∀ K : UnitDyadic,
        Summable (fun I : {I : UnitDyadic // I.toSet ⊆ K.toSet} ↦
          (⨍ x in I.1.toSet, W x ∂volume) * A I.1 * (⨍ x in I.1.toSet, W x ∂volume)) ∧
        K.length⁻¹ • ∑' I : {I : UnitDyadic // I.toSet ⊆ K.toSet},
          (⨍ x in I.1.toSet, W x ∂volume) * A I.1 * (⨍ x in I.1.toSet, W x ∂volume) ≤
          c • ⨍ x in K.toSet, W x ∂volume := Iff.rfl

/-- Existence of a positive unit-interval matrix Carleson testing constant $c > 0$. -/
def IsMatrixCarlesonTestingOn (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ HasMatrixCarlesonTestingOn W A c

@[simp, grind =] theorem isMatrixCarlesonTestingOn_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixCarlesonTestingOn W A ↔
      ∃ c : ℝ, 0 < c ∧ HasMatrixCarlesonTestingOn W A c := Iff.rfl

/-- Unit-interval matrix Carleson $L^2_W([0, 1)) \to \ell^2(\mathcal{D}([0, 1)))$ embedding with
constant $c$. -/
def HasMatrixCarlesonEmbeddingOn (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) : Prop :=
  ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W f →
    ∑' I : UnitDyadic, ENNReal.ofReal
      (‖(CFC.sqrt (A I)).toEuclideanLin
        (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2) ≤
      ENNReal.ofReal c * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f

@[simp, grind =] theorem hasMatrixCarlesonEmbeddingOn_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} :
    HasMatrixCarlesonEmbeddingOn W A c ↔
      ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W f →
        ∑' I : UnitDyadic, ENNReal.ofReal
          (‖(CFC.sqrt (A I)).toEuclideanLin
            (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2) ≤
          ENNReal.ofReal c * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f := Iff.rfl

/-- Existence of a positive unit-interval matrix Carleson embedding constant $c > 0$. -/
def IsMatrixCarlesonEmbeddingOn (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ HasMatrixCarlesonEmbeddingOn W A c

@[simp, grind =] theorem isMatrixCarlesonEmbeddingOn_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixCarlesonEmbeddingOn W A ↔
      ∃ c : ℝ, 0 < c ∧ HasMatrixCarlesonEmbeddingOn W A c := Iff.rfl

/-- Best (infimum) nonnegative constant $c_{(\mathrm{i})}$ on $\mathcal{D}([0, 1))$. -/
noncomputable def matrixCarlesonTestingConstOn (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonTestingOn W A c}

theorem matrixCarlesonTestingConstOn_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ) :
    matrixCarlesonTestingConstOn W A =
      sInf {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonTestingOn W A c} := rfl

/-- Best (infimum) nonnegative constant $c_{(\mathrm{ii})}$ on $\mathcal{D}([0, 1))$. -/
noncomputable def matrixCarlesonEmbeddingConstOn (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonEmbeddingOn W A c}

theorem matrixCarlesonEmbeddingConstOn_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ) :
    matrixCarlesonEmbeddingConstOn W A =
      sInf {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonEmbeddingOn W A c} := rfl

private lemma bddBelow_nonneg_pred (P : ℝ → Prop) : BddBelow {c : ℝ | 0 ≤ c ∧ P c} :=
  ⟨0, fun _ h ↦ h.1⟩

private lemma bddBelow_pos_pred (P : ℝ → Prop) : BddBelow {c : ℝ | 0 < c ∧ P c} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- Upward-closed predicates `P` with `∃ c > 0, P c` have identical `sInf` over `c > 0` and
`c ≥ 0`. -/
private lemma csInf_pos_eq_csInf_nonneg {P : ℝ → Prop}
    (hmono : ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ → P c₁ → P c₂) (hex : ∃ c : ℝ, 0 < c ∧ P c) :
    sInf {c : ℝ | 0 < c ∧ P c} = sInf {c : ℝ | 0 ≤ c ∧ P c} := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hex
  have hne_pos : {c : ℝ | 0 < c ∧ P c}.Nonempty := ⟨c₀, hc₀_pos, hc₀⟩
  have hne_nn : {c : ℝ | 0 ≤ c ∧ P c}.Nonempty := ⟨c₀, hc₀_pos.le, hc₀⟩
  refine le_antisymm ?_ (csInf_le_csInf (bddBelow_nonneg_pred P) hne_pos fun _ h ↦ ⟨h.1.le, h.2⟩)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← sub_le_iff_le_add]
  refine le_csInf hne_nn fun c hc ↦ ?_
  rw [sub_le_iff_le_add]
  exact csInf_le (bddBelow_pos_pred P)
    ⟨add_pos_of_nonneg_of_pos hc.1 hε, hmono (le_add_of_nonneg_right hε.le) hc.2⟩

theorem HasMatrixCarlesonTestingFull.mono {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (h : HasMatrixCarlesonTestingFull W A c₁) :
    HasMatrixCarlesonTestingFull W A c₂ := fun K ↦
  ⟨(h K).1, (h K).2.trans <| smul_le_smul_of_posSemidef hc <|
    let hWK := hW.isMatrixWeightOn_dyadicInterval K
    (Matrix.posDef_setAverage hWK.2.1 K.volume_toSet_pos K.volume_toSet_ne_top
      hWK.2.2).posSemidef⟩

theorem HasMatrixCarlesonEmbeddingFull.mono {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (h : HasMatrixCarlesonEmbeddingFull W A c₁) :
    HasMatrixCarlesonEmbeddingFull W A c₂ := fun f hf ↦
  (h f hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)

theorem HasMatrixCarlesonTestingOn.mono {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (h : HasMatrixCarlesonTestingOn W A c₁) :
    HasMatrixCarlesonTestingOn W A c₂ := fun K ↦
  ⟨(h K).1, (h K).2.trans <| smul_le_smul_of_posSemidef hc <|
    let hWK := hW.mono K.toSet_subset_Ico
    (Matrix.posDef_setAverage hWK.2.1 K.volume_toSet_pos K.volume_toSet_ne_top
      hWK.2.2).posSemidef⟩

theorem HasMatrixCarlesonEmbeddingOn.mono {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (h : HasMatrixCarlesonEmbeddingOn W A c₁) :
    HasMatrixCarlesonEmbeddingOn W A c₂ := fun f hf ↦
  (h f hf).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)

/-- Agreement of `sInf {c > 0 | ...}` and `matrixCarlesonTestingConstFull` when testing holds. -/
theorem csInf_pos_eq_matrixCarlesonTestingConstFull {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    (h : IsMatrixCarlesonTestingFull W A) :
    sInf {c : ℝ | 0 < c ∧ HasMatrixCarlesonTestingFull W A c} =
      matrixCarlesonTestingConstFull W A :=
  csInf_pos_eq_csInf_nonneg (fun hc ht ↦ ht.mono hW hc) h

/-- Agreement of `sInf {c > 0 | ...}` and `matrixCarlesonEmbeddingConstFull` when embedding
holds. -/
theorem csInf_pos_eq_matrixCarlesonEmbeddingConstFull {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    (h : IsMatrixCarlesonEmbeddingFull W A) :
    sInf {c : ℝ | 0 < c ∧ HasMatrixCarlesonEmbeddingFull W A c} =
      matrixCarlesonEmbeddingConstFull W A :=
  csInf_pos_eq_csInf_nonneg (fun hc he ↦ he.mono hc) h

/-- Agreement of `sInf {c > 0 | ...}` and `matrixCarlesonTestingConstOn` when testing holds. -/
theorem csInf_pos_eq_matrixCarlesonTestingConstOn {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    (h : IsMatrixCarlesonTestingOn W A) :
    sInf {c : ℝ | 0 < c ∧ HasMatrixCarlesonTestingOn W A c} =
      matrixCarlesonTestingConstOn W A :=
  csInf_pos_eq_csInf_nonneg (fun hc ht ↦ ht.mono hW hc) h

/-- Agreement of `sInf {c > 0 | ...}` and `matrixCarlesonEmbeddingConstOn` when embedding holds. -/
theorem csInf_pos_eq_matrixCarlesonEmbeddingConstOn {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    (h : IsMatrixCarlesonEmbeddingOn W A) :
    sInf {c : ℝ | 0 < c ∧ HasMatrixCarlesonEmbeddingOn W A c} =
      matrixCarlesonEmbeddingConstOn W A :=
  csInf_pos_eq_csInf_nonneg (fun hc he ↦ he.mono hc) h

/-- Testing implication `(ii) ⇒ (i)` on $\mathcal{D}(\mathbb{R})$: testing the Carleson embedding
on indicator functions $f = \mathbf{1}_K v$ yields Carleson testing with the same constant $c$. -/
theorem HasMatrixCarlesonEmbeddingFull.testing {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ I, (A I).PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hemb : HasMatrixCarlesonEmbeddingFull W A c) :
    HasMatrixCarlesonTestingFull W A c := by
  classical
  intro K
  let avgW : DyadicInterval → Matrix (Fin d) (Fin d) ℝ := fun I ↦ ⨍ x in I.toSet, W x ∂volume
  have hWK := hW.isMatrixWeightOn_dyadicInterval K
  have havgW_pd (I : DyadicInterval) : (avgW I).PosDef :=
    let hWI := hW.isMatrixWeightOn_dyadicInterval I
    Matrix.posDef_setAverage hWI.2.1 I.volume_toSet_pos I.volume_toSet_ne_top hWI.2.2
  have hterm_psd (I : DyadicInterval) : (avgW I * A I * avgW I).PosSemidef := by
    simpa only [(havgW_pd I).isHermitian.eq] using (hA I).conjTranspose_mul_mul_same (avgW I)
  have hfin (s : Finset {I : DyadicInterval // I.toSet ⊆ K.toSet}) :
      ∑ I ∈ s, avgW I.1 * A I.1 * avgW I.1 ≤ K.length • (c • avgW K) := by
    have hs_psd : (∑ I ∈ s, avgW I.1 * A I.1 * avgW I.1).PosSemidef :=
      Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
        fun I _ ↦ hterm_psd I.1
    have hRHS_herm : (K.length • (c • avgW K)).IsHermitian := by
      rw [smul_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (havgW_pd K).isHermitian.eq]
    refine (Matrix.le_iff_forall_inner_toEuclideanLin_le hs_psd.isHermitian hRHS_herm).mpr
      fun v ↦ ?_
    let f : ℝ → EuclideanSpace ℝ (Fin d) := K.toSet.indicator fun _ ↦ v
    have hf_norm : matrixWeightedL2ENormSq W f =
        ENNReal.ofReal (K.length * ⟪v, (avgW K).toEuclideanLin v⟫_ℝ) := by
      rw [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_indicator _ K.measurableSet_toSet,
        Set.univ_inter, matrixWeightedL2ENormSqOn_const_vec hWK v]
      have hintK : ∫ x in K.toSet, W x ∂volume = K.length • avgW K := by
        dsimp only [avgW]
        rw [setAverage_eq, K.volume_real_toSet, smul_smul, mul_inv_cancel₀ K.length_pos.ne',
          one_smul]
      rw [hintK, map_smul, LinearMap.smul_apply, inner_smul_right]
    have hf_mem : MemMatrixWeightedL2 W f :=
      ⟨measurable_const.indicator K.measurableSet_toSet, hf_norm ▸ ENNReal.ofReal_lt_top⟩
    have havg_f {I : DyadicInterval} (hIK : I.toSet ⊆ K.toSet) :
        (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume) = (avgW I).toEuclideanLin v := by
      have hind : (fun x ↦ (W x).toEuclideanLin (f x)) =ᵐ[volume.restrict I.toSet]
          fun x ↦ (W x).toEuclideanLin v := by
        filter_upwards [ae_restrict_mem I.measurableSet_toSet] with x hx
        simp [f, Set.indicator_of_mem (hIK hx)]
      rw [setAverage_eq, integral_congr_ae hind, ← setAverage_eq,
        ← Matrix.setAverage_toEuclideanLin (hW.isMatrixWeightOn_dyadicInterval I).2.1 v]
    have hbound := hemb f hf_mem
    have hsum_le : ENNReal.ofReal
        (∑ I ∈ s, ⟪v, (avgW I.1 * A I.1 * avgW I.1).toEuclideanLin v⟫_ℝ) ≤
        ENNReal.ofReal (c * (K.length * ⟪v, (avgW K).toEuclideanLin v⟫_ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun I _ ↦ by
        rw [← Matrix.weightedNorm_sq_of_posSemidef (hterm_psd I.1)]; exact sq_nonneg _]
      calc ∑ I ∈ s, ENNReal.ofReal ⟪v, (avgW I.1 * A I.1 * avgW I.1).toEuclideanLin v⟫_ℝ
          = ∑ I ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, ENNReal.ofReal
              (‖(CFC.sqrt (A I)).toEuclideanLin
                (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2) := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun I _ ↦ congrArg ENNReal.ofReal ?_
            dsimp only [Function.Embedding.coeFn_mk]
            rw [havg_f I.2, ← Matrix.weightedNorm_eq_norm_sqrt (hA I.1),
              ← Matrix.weightedNorm_sq_mul_mul_of_isHermitian (havgW_pd I.1).isHermitian,
              Matrix.weightedNorm_sq_of_posSemidef (hterm_psd I.1)]
        _ ≤ ∑' I : DyadicInterval, ENNReal.ofReal
              (‖(CFC.sqrt (A I)).toEuclideanLin
                (⨍ x in I.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2) :=
            sum_le_tsum _
        _ ≤ ENNReal.ofReal c * matrixWeightedL2ENormSq W f := hbound
        _ = ENNReal.ofReal (c * (K.length * ⟪v, (avgW K).toEuclideanLin v⟫_ℝ)) := by
            rw [hf_norm, ← ENNReal.ofReal_mul hc]
    have hkv_nn : 0 ≤ K.length * ⟪v, (avgW K).toEuclideanLin v⟫_ℝ :=
      mul_nonneg K.length_pos.le (by
        rw [← Matrix.weightedNorm_sq_of_posSemidef (havgW_pd K).posSemidef]; exact sq_nonneg _)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hkv_nn)).mp hsum_le
    simpa only [map_sum, LinearMap.sum_apply, inner_sum, map_smul, LinearMap.smul_apply,
      inner_smul_right, mul_left_comm c K.length] using hreal
  exact DyadicInterval.posSemidef_testing_of_finset K (fun I ↦ hterm_psd I.1)
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (havgW_pd K).isHermitian.eq]) hfin

/-- Embedding implication `(i) ⇒ (ii)` on $\mathcal{D}(\mathbb{R})$ with explicit constant
$C(d) c = \max(1, 4 e^2 d^2) c$. -/
theorem HasMatrixCarlesonTestingFull.embedding {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ I, (A I).PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (htest : HasMatrixCarlesonTestingFull W A c) :
    HasMatrixCarlesonEmbeddingFull W A (matrixCarlesonDimConst d * c) := by
  have hfin_test (F : Finset DyadicInterval) (K : DyadicInterval) :
      K.length⁻¹ • ∑ I ∈ F with I.toSet ⊆ K.toSet,
        (⨍ x in I.toSet, W x ∂volume) * A I * (⨍ x in I.toSet, W x ∂volume) ≤
        c • ⨍ x in K.toSet, W x ∂volume := by
    obtain ⟨hsum, htsum⟩ := htest K
    let s : Finset {I : DyadicInterval // I.toSet ⊆ K.toSet} :=
      F.subtype fun I ↦ I.toSet ⊆ K.toSet
    have hsum_eq : (∑ I ∈ F with I.toSet ⊆ K.toSet,
        (⨍ x in I.toSet, W x ∂volume) * A I * (⨍ x in I.toSet, W x ∂volume)) =
        ∑ J ∈ s, (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume) :=
      (Finset.sum_subtype_eq_sum_filter _).symm
    have hterm_psd (J : {I : DyadicInterval // I.toSet ⊆ K.toSet}) :
        ((⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume)).PosSemidef := by
      have hWI := hW.isMatrixWeightOn_dyadicInterval J.1
      have hpd := Matrix.posDef_setAverage hWI.2.1 J.1.volume_toSet_pos J.1.volume_toSet_ne_top
        hWI.2.2
      simpa only [hpd.isHermitian.eq] using
        (hA J.1).conjTranspose_mul_mul_same (⨍ x in J.1.toSet, W x ∂volume)
    have hs_psd : (∑ J ∈ s,
        (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume)).PosSemidef :=
      Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
        fun J _ ↦ hterm_psd J
    have htsum_herm : (∑' J : {I : DyadicInterval // I.toSet ⊆ K.toSet},
        (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume)).IsHermitian := by
      let Hconj : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
            map_smul' := fun _ _ ↦ by simp }
      change Hconj _ = _; rw [Hconj.map_tsum hsum]
      exact tsum_congr fun J ↦ (hterm_psd J).isHermitian.eq
    have hle_tsum : ∑ J ∈ s,
        (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume) ≤
        ∑' J : {I : DyadicInterval // I.toSet ⊆ K.toSet},
          (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume) :=
      (Matrix.le_iff_forall_inner_toEuclideanLin_le hs_psd.isHermitian htsum_herm).mpr fun u ↦ by
        let q : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ ⟪u, M.toEuclideanLin u⟫_ℝ
            map_add' := fun _ _ ↦ by simp [inner_add_right]
            map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
        change q _ ≤ q _
        rw [q.map_tsum hsum, map_sum q]
        exact (q.summable hsum).sum_le_tsum s fun J _ ↦ by
          change 0 ≤ ⟪u, _⟫_ℝ
          rw [← Matrix.weightedNorm_sq_of_posSemidef (hterm_psd J)]; exact sq_nonneg _
    rw [hsum_eq]
    exact (smul_le_smul_of_nonneg (inv_nonneg.mpr K.length_pos.le) hle_tsum).trans htsum
  intro f hf
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine (finset_carleson_embedding_le hW F (fun I _ ↦ hA I) hc (hfin_test F) hf).trans ?_
  gcongr
  exact four_mul_exp_sq_mul_sq_le_matrixCarlesonDimConst d

/-- **Culiuc--Treil Matrix-Weighted Carleson Embedding Theorem** on $\mathcal{D}(\mathbb{R})$:
for any matrix weight $W$ and positive-semidefinite (in particular positive-definite) sequence
$(A_I)_{I \in \mathcal{D}(\mathbb{R})}$, Carleson testing `(i)` holds if and only if the
$L^2_W \to \ell^2$ Carleson embedding `(ii)` holds. -/
theorem matrixCarlesonEmbeddingFull_iff_testing {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ I, (A I).PosSemidef) :
    IsMatrixCarlesonTestingFull W A ↔ IsMatrixCarlesonEmbeddingFull W A :=
  ⟨fun ⟨c, hc, ht⟩ ↦ ⟨matrixCarlesonDimConst d * c,
      mul_pos (matrixCarlesonDimConst_pos d) hc, ht.embedding hW hA hc.le⟩,
    fun ⟨c, hc, he⟩ ↦ ⟨c, hc, he.testing hW hA hc.le⟩⟩

/-- **Best-constant comparison in Culiuc--Treil's Theorem** on $\mathcal{D}(\mathbb{R})$:
whenever `(i)` (or equivalently `(ii)`) holds, the best constants satisfy
$0 \le c_{(\mathrm{i})} \le c_{(\mathrm{ii})} \le C(d)\,c_{(\mathrm{i})}$ with
$C(d) = \max(1, 4 e^2 d^2) > 0$ depending only on $d$. -/
theorem matrixCarlesonFull_bestConst_bounds {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeight W) {A : DyadicInterval → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ I, (A I).PosSemidef) (h : IsMatrixCarlesonTestingFull W A) :
    0 ≤ matrixCarlesonTestingConstFull W A ∧
      matrixCarlesonTestingConstFull W A ≤ matrixCarlesonEmbeddingConstFull W A ∧
      matrixCarlesonEmbeddingConstFull W A ≤
        matrixCarlesonDimConst d * matrixCarlesonTestingConstFull W A := by
  obtain ⟨c₀, hc₀_pos, hc₀_test⟩ := h
  have hne₁ : {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonTestingFull W A c}.Nonempty :=
    ⟨c₀, hc₀_pos.le, hc₀_test⟩
  have hne₂ : {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonEmbeddingFull W A c}.Nonempty :=
    ⟨matrixCarlesonDimConst d * c₀,
      mul_nonneg (matrixCarlesonDimConst_pos d).le hc₀_pos.le,
      hc₀_test.embedding hW hA hc₀_pos.le⟩
  refine ⟨le_csInf hne₁ fun _ hc ↦ hc.1,
    le_csInf hne₂ fun c hc ↦ csInf_le (bddBelow_nonneg_pred _) ⟨hc.1, hc.2.testing hW hA hc.1⟩,
    ?_⟩
  rw [← div_le_iff₀' (matrixCarlesonDimConst_pos d)]
  refine le_csInf hne₁ fun c hc ↦ ?_
  rw [div_le_iff₀' (matrixCarlesonDimConst_pos d)]
  exact csInf_le (bddBelow_nonneg_pred _)
    ⟨mul_nonneg (matrixCarlesonDimConst_pos d).le hc.1, hc.2.embedding hW hA hc.1⟩

/-- Extension of a `[0, 1)` matrix weight `W` to a global matrix weight equal to `W` on `[0, 1)`
and `1` outside `[0, 1)`. -/
noncomputable def extendWeightUnit (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  by classical exact if x ∈ Set.Ico (0 : ℝ) 1 then W x else 1

theorem isMatrixWeight_extendWeightUnit {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) :
    IsMatrixWeight (extendWeightUnit W) := by
  classical
  have hm : Measurable (extendWeightUnit W) := hW.1.piecewise measurableSet_Ico measurable_const
  have hpd : ∀ x, (extendWeightUnit W x).PosDef := fun x ↦ by
    dsimp only [extendWeightUnit]
    split_ifs with hx
    · exact hW.2.2 x hx
    · exact Matrix.PosDef.one
  have hloc : LocallyIntegrable (extendWeightUnit W) volume := by
    have hdiff_eq : (fun x ↦ extendWeightUnit W x - 1) =
        (Set.Ico (0 : ℝ) 1).indicator (fun x ↦ W x - 1) := by
      ext x i j; dsimp only [extendWeightUnit]; by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [hx]
    have hint_diff : Integrable (fun x ↦ extendWeightUnit W x - 1) volume := by
      rw [hdiff_eq, integrable_indicator_iff measurableSet_Ico]
      exact hW.2.1.sub (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
    have hsum_eq : (fun x ↦ extendWeightUnit W x - 1) + (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) =
        extendWeightUnit W := by ext x i j; simp
    exact hsum_eq ▸ hint_diff.locallyIntegrable.add (locallyIntegrable_const 1)
  exact ⟨hm, hloc, hpd⟩

theorem extendWeightUnit_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    extendWeightUnit W x = by classical exact if x ∈ Set.Ico (0 : ℝ) 1 then W x else 1 := rfl

@[simp, grind =] theorem extendWeightUnit_eq_of_mem {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) : extendWeightUnit W x = W x := by
  classical simp [extendWeightUnit, hx]

@[simp, grind =] theorem extendWeightUnit_eq_one_of_notMem {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) : extendWeightUnit W x = 1 := by
  classical simp [extendWeightUnit, hx]

/-- Extension of a `UnitDyadic` sequence `A` by `0` outside `[0, 1)`. -/
private noncomputable def extendCarlesonUnit (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ)
    (I : DyadicInterval) : Matrix (Fin d) (Fin d) ℝ :=
  by classical exact if hI : I.toSet ⊆ Set.Ico (0 : ℝ) 1 then A (I.toUnitDyadic hI) else 0

private theorem extendCarlesonUnit_of_subset {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    {I : DyadicInterval} (hI : I.toSet ⊆ Set.Ico (0 : ℝ) 1) :
    extendCarlesonUnit A I = A (I.toUnitDyadic hI) := by
  classical simp [extendCarlesonUnit, hI]

private theorem extendCarlesonUnit_of_not_subset {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    {I : DyadicInterval} (hI : ¬ I.toSet ⊆ Set.Ico (0 : ℝ) 1) :
    extendCarlesonUnit A I = 0 := by
  classical simp [extendCarlesonUnit, hI]

private theorem extendCarlesonUnit_ofUnitDyadic (A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ)
    (J : UnitDyadic) :
    extendCarlesonUnit A (DyadicInterval.ofUnitDyadic J) = A J := by
  have hsub : (DyadicInterval.ofUnitDyadic J).toSet ⊆ Set.Ico (0 : ℝ) 1 := by
    rw [DyadicInterval.toSet_ofUnitDyadic]; exact J.toSet_subset_Ico
  rw [extendCarlesonUnit_of_subset hsub]
  exact congrArg A (DyadicInterval.toUnitDyadic_ofUnitDyadic J)

/-- Testing implication `(ii) ⇒ (i)` on $\mathcal{D}([0, 1))$. -/
theorem HasMatrixCarlesonEmbeddingOn.testing {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ I, (A I).PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hemb : HasMatrixCarlesonEmbeddingOn W A c) :
    HasMatrixCarlesonTestingOn W A c := by
  classical
  let W' := extendWeightUnit W
  let A' := extendCarlesonUnit A
  have hW' : IsMatrixWeight W' := isMatrixWeight_extendWeightUnit hW
  have hA' : ∀ I, (A' I).PosSemidef := fun I ↦ by
    by_cases hI : I.toSet ⊆ Set.Ico (0 : ℝ) 1
    · dsimp only [A']; rw [extendCarlesonUnit_of_subset hI]; exact hA _
    · dsimp only [A']; rw [extendCarlesonUnit_of_not_subset hI]; exact Matrix.PosSemidef.zero
  have hemb' : HasMatrixCarlesonEmbeddingFull W' A' c := by
    intro f hf
    have hEq01 : matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f =
        matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W' f :=
      setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
        dsimp only [W']; rw [extendWeightUnit_eq_of_mem hx]
    have hf01 : MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W f := ⟨hf.1, by
      rw [hEq01]
      exact (hf.memMatrixWeightedL2On _).2⟩
    have htsum_eq :
        (∑' I : DyadicInterval, ENNReal.ofReal
          (‖(CFC.sqrt (A' I)).toEuclideanLin
            (⨍ x in I.toSet, (W' x).toEuclideanLin (f x) ∂volume)‖ ^ 2)) =
        ∑' J : UnitDyadic, ENNReal.ofReal
          (‖(CFC.sqrt (A J)).toEuclideanLin
            (⨍ x in J.toSet, (W x).toEuclideanLin (f x) ∂volume)‖ ^ 2) := by
      let g : DyadicInterval → ℝ≥0∞ := fun I ↦ ENNReal.ofReal
        (‖(CFC.sqrt (A' I)).toEuclideanLin
          (⨍ x in I.toSet, (W' x).toEuclideanLin (f x) ∂volume)‖ ^ 2)
      have hsupp : Function.support g ⊆ Set.range DyadicInterval.ofUnitDyadic :=
        Function.support_subset_iff'.mpr fun I hnot ↦ by
          have hnot01 : ¬ I.toSet ⊆ Set.Ico (0 : ℝ) 1 := fun hsub ↦
            hnot ⟨I.toUnitDyadic hsub, DyadicInterval.ofUnitDyadic_toUnitDyadic I hsub⟩
          dsimp only [g, A']
          rw [extendCarlesonUnit_of_not_subset hnot01]
          simp
      rw [← DyadicInterval.ofUnitDyadic_injective.tsum_eq hsupp]
      refine tsum_congr fun J ↦ congrArg ENNReal.ofReal ?_
      have hA_eq : A' (DyadicInterval.ofUnitDyadic J) = A J :=
        extendCarlesonUnit_ofUnitDyadic A J
      have havg_eq : (⨍ x in (DyadicInterval.ofUnitDyadic J).toSet,
          (W' x).toEuclideanLin (f x) ∂volume) =
          ⨍ x in J.toSet, (W x).toEuclideanLin (f x) ∂volume := by
        rw [DyadicInterval.toSet_ofUnitDyadic, setAverage_eq, setAverage_eq]
        refine congrArg (_ • ·) (setIntegral_congr_fun J.measurableSet_toSet fun x hx ↦ ?_)
        dsimp only [W']; rw [extendWeightUnit_eq_of_mem (J.toSet_subset_Ico hx)]
      rw [hA_eq, havg_eq]
    rw [htsum_eq]
    refine (hemb f hf01).trans (mul_le_mul_right ?_ _)
    rw [hEq01, matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_def,
      matrixWeightedL2ENormSqOn_def, Measure.restrict_univ]
    exact setLIntegral_le_lintegral _ _
  have htest' := hemb'.testing hW' hA' hc
  intro K
  obtain ⟨hsum', hle'⟩ := htest' (DyadicInterval.ofUnitDyadic K)
  let e : {I : UnitDyadic // I.toSet ⊆ K.toSet} ≃
      {I : DyadicInterval // I.toSet ⊆ (DyadicInterval.ofUnitDyadic K).toSet} :=
    { toFun := fun I ↦ ⟨DyadicInterval.ofUnitDyadic I.1, by simpa using I.2⟩
      invFun := fun I ↦ ⟨I.1.toUnitDyadic (I.2.trans K.toSet_subset_Ico), by
        have hEq : (I.1.toUnitDyadic (I.2.trans K.toSet_subset_Ico)).toSet = I.1.toSet := by
          rw [← DyadicInterval.toSet_ofUnitDyadic, DyadicInterval.ofUnitDyadic_toUnitDyadic]
        rw [hEq]; exact I.2⟩
      left_inv := fun I ↦ Subtype.ext (DyadicInterval.toUnitDyadic_ofUnitDyadic I.1)
      right_inv := fun I ↦ Subtype.ext
        (DyadicInterval.ofUnitDyadic_toUnitDyadic I.1 (I.2.trans K.toSet_subset_Ico)) }
  have havgW_unit (J : UnitDyadic) :
      (⨍ x in (DyadicInterval.ofUnitDyadic J).toSet, W' x ∂volume) =
        ⨍ x in J.toSet, W x ∂volume := by
    rw [DyadicInterval.toSet_ofUnitDyadic, setAverage_eq, setAverage_eq]
    exact congrArg (_ • ·) (setIntegral_congr_fun J.measurableSet_toSet fun x hx ↦ by
      dsimp only [W']; rw [extendWeightUnit_eq_of_mem (J.toSet_subset_Ico hx)])
  have hfun_eq : (fun I : {I : UnitDyadic // I.toSet ⊆ K.toSet} ↦
      (⨍ x in I.1.toSet, W x ∂volume) * A I.1 * (⨍ x in I.1.toSet, W x ∂volume)) =
      (fun J : {I : DyadicInterval // I.toSet ⊆ (DyadicInterval.ofUnitDyadic K).toSet} ↦
        (⨍ x in J.1.toSet, W' x ∂volume) * A' J.1 * (⨍ x in J.1.toSet, W' x ∂volume)) ∘ e := by
    funext I
    change _ = (⨍ x in (DyadicInterval.ofUnitDyadic I.1).toSet, W' x ∂volume) *
      A' (DyadicInterval.ofUnitDyadic I.1) *
      (⨍ x in (DyadicInterval.ofUnitDyadic I.1).toSet, W' x ∂volume)
    have hA_eq : A' (DyadicInterval.ofUnitDyadic I.1) = A I.1 :=
      extendCarlesonUnit_ofUnitDyadic A I.1
    rw [havgW_unit I.1, hA_eq]
  rw [hfun_eq]
  refine ⟨e.summable_iff.mpr hsum', ?_⟩
  have hts := Equiv.tsum_eq (α := Matrix (Fin d) (Fin d) ℝ) e
    (fun J ↦ (⨍ x in J.1.toSet, W' x ∂volume) * A' J.1 * (⨍ x in J.1.toSet, W' x ∂volume))
  change K.length⁻¹ • ∑' I : {I : UnitDyadic // I.toSet ⊆ K.toSet},
      ((fun J : {I : DyadicInterval // I.toSet ⊆ (DyadicInterval.ofUnitDyadic K).toSet} ↦
        (⨍ x in J.1.toSet, W' x ∂volume) * A' J.1 * (⨍ x in J.1.toSet, W' x ∂volume)) (e I)) ≤ _
  rw [hts]
  simpa only [DyadicInterval.length_ofUnitDyadic, havgW_unit K] using hle'

private theorem setAverage_extendWeightUnit_ofUnitDyadic (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (J : UnitDyadic) :
    (⨍ x in (DyadicInterval.ofUnitDyadic J).toSet, extendWeightUnit W x ∂volume) =
      ⨍ x in J.toSet, W x ∂volume := by
  rw [DyadicInterval.toSet_ofUnitDyadic, setAverage_eq, setAverage_eq]
  exact congrArg (_ • ·) (setIntegral_congr_fun J.measurableSet_toSet fun x hx ↦
    extendWeightUnit_eq_of_mem (J.toSet_subset_Ico hx))

private theorem hasMatrixCarlesonTestingFull_extendUnit_superset
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W)
    {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (htest : HasMatrixCarlesonTestingOn W A c) {K : DyadicInterval}
    (hsup : Set.Ico (0 : ℝ) 1 ⊆ K.toSet) :
    let W' := extendWeightUnit W
    let A' := extendCarlesonUnit A
    Summable (fun I : {I : DyadicInterval // I.toSet ⊆ K.toSet} ↦
      (⨍ x in I.1.toSet, W' x ∂volume) * A' I.1 * (⨍ x in I.1.toSet, W' x ∂volume)) ∧
    K.length⁻¹ • ∑' I : {I : DyadicInterval // I.toSet ⊆ K.toSet},
      (⨍ x in I.1.toSet, W' x ∂volume) * A' I.1 * (⨍ x in I.1.toSet, W' x ∂volume) ≤
      c • ⨍ x in K.toSet, W' x ∂volume := by
  intro W' A'
  have hW' : IsMatrixWeight W' := isMatrixWeight_extendWeightUnit hW
  obtain ⟨hsum_root, hle_root⟩ := htest UnitDyadic.root
  let fK : {I : DyadicInterval // I.toSet ⊆ K.toSet} → Matrix (Fin d) (Fin d) ℝ :=
    fun I ↦ (⨍ x in I.1.toSet, W' x ∂volume) * A' I.1 * (⨍ x in I.1.toSet, W' x ∂volume)
  let g : {I : UnitDyadic // I.toSet ⊆ UnitDyadic.root.toSet} →
      {I : DyadicInterval // I.toSet ⊆ K.toSet} :=
    fun J ↦ ⟨DyadicInterval.ofUnitDyadic J.1, J.1.toSet_subset_Ico.trans hsup⟩
  have hg_inj : Function.Injective g := fun J₁ J₂ h ↦
    Subtype.ext (DyadicInterval.ofUnitDyadic_injective (congrArg Subtype.val h))
  have hsupp : ∀ I : {I : DyadicInterval // I.toSet ⊆ K.toSet},
      I ∉ Set.range g → fK I = 0 := fun I hnot ↦ by
    have hnot01 : ¬ I.1.toSet ⊆ Set.Ico (0 : ℝ) 1 := fun hI01 ↦
      hnot ⟨⟨I.1.toUnitDyadic hI01, by
        rw [UnitDyadic.toSet_root, ← DyadicInterval.toSet_ofUnitDyadic,
          DyadicInterval.ofUnitDyadic_toUnitDyadic]
        exact hI01⟩,
        Subtype.ext (DyadicInterval.ofUnitDyadic_toUnitDyadic I.1 hI01)⟩
    dsimp only [fK, A']
    rw [extendCarlesonUnit_of_not_subset hnot01, Matrix.mul_zero, Matrix.zero_mul]
  have hcomp_eq : fK ∘ g = fun J : {I : UnitDyadic // I.toSet ⊆ UnitDyadic.root.toSet} ↦
      (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume) := by
    funext J; dsimp only [Function.comp_apply, fK, g, W', A']
    rw [setAverage_extendWeightUnit_ofUnitDyadic W J.1, extendCarlesonUnit_ofUnitDyadic A J.1]
  have hsumK : Summable fK := by
    obtain ⟨a, ha⟩ := (hcomp_eq ▸ hsum_root : Summable (fK ∘ g))
    exact ⟨a, (hg_inj.hasSum_iff hsupp).mp ha⟩
  refine ⟨hsumK, ?_⟩
  have htsum_eq : ∑' I, fK I =
      ∑' J : {I : UnitDyadic // I.toSet ⊆ UnitDyadic.root.toSet},
        (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume) := by
    rw [← hg_inj.tsum_eq (Function.support_subset_iff'.mpr hsupp)]
    exact tsum_congr (congrFun hcomp_eq)
  change K.length⁻¹ • ∑' I, fK I ≤ _
  rw [htsum_eq]
  rw [UnitDyadic.length_root, inv_one, one_smul] at hle_root
  have hint_le :
      (⨍ x in UnitDyadic.root.toSet, W x ∂volume) ≤ ∫ x in K.toSet, W' x ∂volume := by
    have hroot_eq : (⨍ x in UnitDyadic.root.toSet, W x ∂volume) =
        ∫ x in Set.Ico (0 : ℝ) 1, W' x ∂volume := by
      rw [UnitDyadic.toSet_root, setAverage_eq, Real.volume_real_Ico, sub_zero,
        max_eq_left zero_le_one, inv_one, one_smul]
      exact setIntegral_congr_fun measurableSet_Ico fun x hx ↦
        (extendWeightUnit_eq_of_mem hx).symm
    rw [hroot_eq]
    have hWK := hW'.isMatrixWeightOn_dyadicInterval K
    have hsplit : ∫ x in K.toSet, W' x ∂volume =
        (∫ x in Set.Ico (0 : ℝ) 1, W' x ∂volume) +
          ∫ x in K.toSet \ Set.Ico (0 : ℝ) 1, W' x ∂volume := by
      rw [← setIntegral_union disjoint_sdiff_self_right
        (K.measurableSet_toSet.diff measurableSet_Ico) (hWK.2.1.mono_set hsup)
        (hWK.2.1.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hsup]
    rw [hsplit, Matrix.le_iff, add_sub_cancel_left]
    exact Matrix.posSemidef_setIntegral (hWK.2.1.mono_set Set.sdiff_subset)
      fun x _ ↦ (hW'.2.2 x).posSemidef
  have htot := hle_root.trans (smul_le_smul_of_nonneg hc hint_le)
  have hscale := smul_le_smul_of_nonneg (inv_nonneg.mpr K.length_pos.le) htot
  rwa [smul_comm K.length⁻¹ c, ← K.volume_real_toSet, ← setAverage_eq,
    K.volume_real_toSet] at hscale

private theorem hasMatrixCarlesonTestingFull_extendUnit
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W)
    {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (htest : HasMatrixCarlesonTestingOn W A c) :
    HasMatrixCarlesonTestingFull (extendWeightUnit W) (extendCarlesonUnit A) c := by
  let W' := extendWeightUnit W
  let A' := extendCarlesonUnit A
  have hW' : IsMatrixWeight W' := isMatrixWeight_extendWeightUnit hW
  intro K
  rcases DyadicInterval.subset_or_superset_or_disjoint_Ico_zero_one K with hsub | hsup | hdisj
  · let Ku := K.toUnitDyadic hsub
    have hK_eq : DyadicInterval.ofUnitDyadic Ku = K :=
      DyadicInterval.ofUnitDyadic_toUnitDyadic K hsub
    obtain ⟨hsum, hle⟩ := htest Ku
    let e : {I : DyadicInterval // I.toSet ⊆ K.toSet} ≃
        {I : UnitDyadic // I.toSet ⊆ Ku.toSet} :=
      { toFun := fun I ↦ ⟨I.1.toUnitDyadic (I.2.trans hsub), by
          have h1 : (I.1.toUnitDyadic (I.2.trans hsub)).toSet = I.1.toSet := by
            rw [← DyadicInterval.toSet_ofUnitDyadic, DyadicInterval.ofUnitDyadic_toUnitDyadic]
          have h2 : Ku.toSet = K.toSet := by
            rw [← DyadicInterval.toSet_ofUnitDyadic, hK_eq]
          rw [h1, h2]; exact I.2⟩
        invFun := fun I ↦ ⟨DyadicInterval.ofUnitDyadic I.1, by
          rw [← hK_eq]; simpa using I.2⟩
        left_inv := fun I ↦ Subtype.ext
          (DyadicInterval.ofUnitDyadic_toUnitDyadic I.1 (I.2.trans hsub))
        right_inv := fun I ↦ Subtype.ext (DyadicInterval.toUnitDyadic_ofUnitDyadic I.1) }
    have hfun_eq : (fun I : {I : DyadicInterval // I.toSet ⊆ K.toSet} ↦
        (⨍ x in I.1.toSet, W' x ∂volume) * A' I.1 * (⨍ x in I.1.toSet, W' x ∂volume)) =
        (fun J : {I : UnitDyadic // I.toSet ⊆ Ku.toSet} ↦
          (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume)) ∘ e := by
      funext I
      have hI01 : I.1.toSet ⊆ Set.Ico (0 : ℝ) 1 := I.2.trans hsub
      change _ = (⨍ x in (I.1.toUnitDyadic hI01).toSet, W x ∂volume) *
        A (I.1.toUnitDyadic hI01) * (⨍ x in (I.1.toUnitDyadic hI01).toSet, W x ∂volume)
      have hI_eq := DyadicInterval.ofUnitDyadic_toUnitDyadic I.1 hI01
      have havg_I : (⨍ x in I.1.toSet, W' x ∂volume) =
          ⨍ x in (I.1.toUnitDyadic hI01).toSet, W x ∂volume := by
        dsimp only [W']
        conv_lhs => rw [← hI_eq]
        exact setAverage_extendWeightUnit_ofUnitDyadic W _
      dsimp only [A']
      rw [extendCarlesonUnit_of_subset hI01, havg_I]
    rw [hfun_eq]
    refine ⟨e.summable_iff.mpr hsum, ?_⟩
    have hts := Equiv.tsum_eq (α := Matrix (Fin d) (Fin d) ℝ) e
      (fun J ↦ (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume))
    change K.length⁻¹ • ∑' I : {I : DyadicInterval // I.toSet ⊆ K.toSet},
        ((fun J : {I : UnitDyadic // I.toSet ⊆ Ku.toSet} ↦
          (⨍ x in J.1.toSet, W x ∂volume) * A J.1 * (⨍ x in J.1.toSet, W x ∂volume)) (e I)) ≤ _
    rw [hts]
    have hlenK : K.length = Ku.length := by rw [← hK_eq, DyadicInterval.length_ofUnitDyadic]
    have havgK : (⨍ x in K.toSet, W' x ∂volume) = ⨍ x in Ku.toSet, W x ∂volume := by
      conv_lhs => rw [← hK_eq]
      exact setAverage_extendWeightUnit_ofUnitDyadic W Ku
    rwa [hlenK, havgK]
  · exact hasMatrixCarlesonTestingFull_extendUnit_superset hW hc htest hsup
  · have hzero : (fun I : {I : DyadicInterval // I.toSet ⊆ K.toSet} ↦
        (⨍ x in I.1.toSet, W' x ∂volume) * A' I.1 * (⨍ x in I.1.toSet, W' x ∂volume)) =
        fun _ ↦ 0 := by
      ext I i j
      have hnot01 : ¬ I.1.toSet ⊆ Set.Ico (0 : ℝ) 1 := fun hsub ↦ by
        obtain ⟨x, hx⟩ := I.1.nonempty_toSet
        exact Set.disjoint_left.mp hdisj (I.2 hx) (hsub hx)
      dsimp only [A']
      rw [extendCarlesonUnit_of_not_subset hnot01, Matrix.mul_zero, Matrix.zero_mul]
    rw [hzero]
    refine ⟨summable_zero, ?_⟩
    rw [tsum_zero, smul_zero, Matrix.le_iff, sub_zero]
    have hWK := hW'.isMatrixWeightOn_dyadicInterval K
    exact (Matrix.posDef_setAverage hWK.2.1 K.volume_toSet_pos K.volume_toSet_ne_top
      hWK.2.2).posSemidef.smul hc

/-- Embedding implication `(i) ⇒ (ii)` on $\mathcal{D}([0, 1))$ with explicit constant
$C(d) c = \max(1, 4 e^2 d^2) c$. -/
theorem HasMatrixCarlesonTestingOn.embedding {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ I, (A I).PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (htest : HasMatrixCarlesonTestingOn W A c) :
    HasMatrixCarlesonEmbeddingOn W A (matrixCarlesonDimConst d * c) := by
  let W' := extendWeightUnit W
  let A' := extendCarlesonUnit A
  have hW' : IsMatrixWeight W' := isMatrixWeight_extendWeightUnit hW
  have hA' : ∀ I, (A' I).PosSemidef := fun I ↦ by
    by_cases hI : I.toSet ⊆ Set.Ico (0 : ℝ) 1
    · dsimp only [A']; rw [extendCarlesonUnit_of_subset hI]; exact hA _
    · dsimp only [A']; rw [extendCarlesonUnit_of_not_subset hI]; exact Matrix.PosSemidef.zero
  have htest' : HasMatrixCarlesonTestingFull W' A' c :=
    hasMatrixCarlesonTestingFull_extendUnit hW hc htest
  have hemb' := htest'.embedding hW' hA' hc
  intro f hf
  let f₀ := (Set.Ico (0 : ℝ) 1).indicator f
  have hnorm_eq : matrixWeightedL2ENormSq W' f₀ =
      matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f := by
    rw [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_indicator _ measurableSet_Ico,
      Set.univ_inter]
    exact setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
      dsimp only [W']; rw [extendWeightUnit_eq_of_mem hx]
  have hf₀ : MemMatrixWeightedL2 W' f₀ :=
    ⟨hf.1.indicator measurableSet_Ico, hnorm_eq ▸ hf.2⟩
  have hbound := hemb' f₀ hf₀
  rw [hnorm_eq] at hbound
  refine le_trans ?_ hbound
  have hinj_le := tsum_comp_le_tsum_of_injective DyadicInterval.ofUnitDyadic_injective
    (fun I : DyadicInterval ↦ ENNReal.ofReal
      (‖(CFC.sqrt (A' I)).toEuclideanLin
        (⨍ x in I.toSet, (W' x).toEuclideanLin (f₀ x) ∂volume)‖ ^ 2))
  refine le_trans (le_of_eq ?_) hinj_le
  refine tsum_congr fun J ↦ congrArg ENNReal.ofReal ?_
  have hA_eq : A' (DyadicInterval.ofUnitDyadic J) = A J :=
    extendCarlesonUnit_ofUnitDyadic A J
  have havg_eq : (⨍ x in (DyadicInterval.ofUnitDyadic J).toSet,
      (W' x).toEuclideanLin (f₀ x) ∂volume) =
      ⨍ x in J.toSet, (W x).toEuclideanLin (f x) ∂volume := by
    rw [DyadicInterval.toSet_ofUnitDyadic, setAverage_eq, setAverage_eq]
    refine congrArg (_ • ·) (setIntegral_congr_fun J.measurableSet_toSet fun x hx ↦ ?_)
    have hx01 := J.toSet_subset_Ico hx
    dsimp only [f₀, W']
    rw [Set.indicator_of_mem hx01, extendWeightUnit_eq_of_mem hx01]
  rw [hA_eq, havg_eq]

/-- **Culiuc--Treil Matrix-Weighted Carleson Embedding Theorem** on $\mathcal{D}([0, 1))$. -/
theorem matrixCarlesonEmbeddingOn_iff_testing {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ I, (A I).PosSemidef) :
    IsMatrixCarlesonTestingOn W A ↔ IsMatrixCarlesonEmbeddingOn W A :=
  ⟨fun ⟨c, hc, ht⟩ ↦ ⟨matrixCarlesonDimConst d * c,
      mul_pos (matrixCarlesonDimConst_pos d) hc, ht.embedding hW hA hc.le⟩,
    fun ⟨c, hc, he⟩ ↦ ⟨c, hc, he.testing hW hA hc.le⟩⟩

/-- **Best-constant comparison in Culiuc--Treil's Theorem** on $\mathcal{D}([0, 1))$. -/
theorem matrixCarlesonOn_bestConst_bounds {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) {A : UnitDyadic → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ I, (A I).PosSemidef) (h : IsMatrixCarlesonTestingOn W A) :
    0 ≤ matrixCarlesonTestingConstOn W A ∧
      matrixCarlesonTestingConstOn W A ≤ matrixCarlesonEmbeddingConstOn W A ∧
      matrixCarlesonEmbeddingConstOn W A ≤
        matrixCarlesonDimConst d * matrixCarlesonTestingConstOn W A := by
  obtain ⟨c₀, hc₀_pos, hc₀_test⟩ := h
  have hne₁ : {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonTestingOn W A c}.Nonempty :=
    ⟨c₀, hc₀_pos.le, hc₀_test⟩
  have hne₂ : {c : ℝ | 0 ≤ c ∧ HasMatrixCarlesonEmbeddingOn W A c}.Nonempty :=
    ⟨matrixCarlesonDimConst d * c₀,
      mul_nonneg (matrixCarlesonDimConst_pos d).le hc₀_pos.le,
      hc₀_test.embedding hW hA hc₀_pos.le⟩
  refine ⟨le_csInf hne₁ fun _ hc ↦ hc.1,
    le_csInf hne₂ fun c hc ↦ csInf_le (bddBelow_nonneg_pred _) ⟨hc.1, hc.2.testing hW hA hc.1⟩,
    ?_⟩
  rw [← div_le_iff₀' (matrixCarlesonDimConst_pos d)]
  refine le_csInf hne₁ fun c hc ↦ ?_
  rw [div_le_iff₀' (matrixCarlesonDimConst_pos d)]
  exact csInf_le (bddBelow_nonneg_pred _)
    ⟨mul_nonneg (matrixCarlesonDimConst_pos d).le hc.1, hc.2.embedding hW hA hc.1⟩

private lemma sum_dyadicScale_le_length (K : DyadicInterval)
    (s : Finset {I : DyadicInterval // I.toSet ⊆ K.toSet}) :
    (∑ I ∈ s, (I.1.length * (2 : ℝ) ^ (-|I.1.level| - 2))) ≤ K.length := by
  let levels : Finset ℤ := s.image fun I ↦ I.1.level
  calc ∑ I ∈ s, (I.1.length * (2 : ℝ) ^ (-|I.1.level| - 2))
      = ∑ ℓ ∈ levels, ∑ I ∈ s with I.1.level = ℓ,
          (I.1.length * (2 : ℝ) ^ (-|I.1.level| - 2)) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ h ↦ Finset.mem_image_of_mem _ h) _).symm
    _ ≤ ∑ ℓ ∈ levels, K.length * (2 : ℝ) ^ (-|ℓ| - 2) := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        obtain ⟨I₀, _, rfl⟩ := Finset.mem_image.mp hℓ
        have hKL : K.level ≤ I₀.1.level := DyadicInterval.level_le_of_subset I₀.2
        have hrew : (∑ I ∈ s with I.1.level = I₀.1.level,
            (I.1.length * (2 : ℝ) ^ (-|I.1.level| - 2))) =
            (∑ I ∈ s with I.1.level = I₀.1.level, I.1.length) *
              (2 : ℝ) ^ (-|I₀.1.level| - 2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        let img : Finset DyadicInterval :=
          (s.filter (fun I ↦ I.1.level = I₀.1.level)).map
            ⟨Subtype.val, Subtype.val_injective⟩
        have himg_sub : img ⊆ DyadicInterval.subLevelFinset K I₀.1.level := fun J hJ ↦ by
          obtain ⟨I, hI, rfl⟩ := Finset.mem_map.mp hJ
          exact DyadicInterval.mem_subLevelFinset.mpr ⟨(Finset.mem_filter.mp hI).2, I.2⟩
        calc ∑ I ∈ s with I.1.level = I₀.1.level, I.1.length
            = ∑ J ∈ img, J.length := by dsimp only [img]; rw [Finset.sum_map]; rfl
          _ ≤ ∑ J ∈ DyadicInterval.subLevelFinset K I₀.1.level, J.length :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun J _ _ ↦ J.length_pos.le
          _ = K.length := DyadicInterval.sum_length_subLevelFinset hKL
    _ = K.length * ∑ ℓ ∈ levels, (2 : ℝ) ^ (-|ℓ| - 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ K.length * 1 := mul_le_mul_of_nonneg_left
        (DyadicInterval.summable_zpow_neg_abs_sub_two.sum_le_tsum levels
          (fun _ _ ↦ by positivity) |>.trans DyadicInterval.tsum_zpow_neg_abs_sub_two_le_one)
        K.length_pos.le
    _ = K.length := mul_one _

private lemma mul_self_le_sq_smul_one {H : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hH0 : H.PosSemidef) (hHc : H ≤ c • 1) :
    H * H ≤ (c ^ 2) • 1 := by
  let S := CFC.sqrt H
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH0.nonneg
  have hpsd := (Matrix.le_iff.mp hHc).conjTranspose_mul_mul_same S
  rw [hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hSS, show S * H * S = H * H by rw [← hSS]; simp only [Matrix.mul_assoc]]
    at hpsd
  exact (Matrix.le_iff.mpr hpsd).trans (by
    simpa only [sq, smul_smul] using smul_le_smul_of_nonneg hc hHc)

/-- Nontrivial `Fin 2` witness and sharpness check for Culiuc--Treil's theorem:
with $W \equiv I_2$, the strictly positive-definite sequence
$A_I = |I| \, 2^{-|\mathrm{level}(I)| - 2} I_2$ satisfies both `IsMatrixCarlesonTestingFull` and
`IsMatrixCarlesonEmbeddingFull` on $\mathcal{D}(\mathbb{R})$, whereas the constant positive-definite
sequence $B_I \equiv I_2$ fails `IsMatrixCarlesonTestingFull` (and hence fails
`IsMatrixCarlesonEmbeddingFull`). -/
theorem matrixCarlesonEmbedding_fin_two_witness :
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let A : DyadicInterval → Matrix (Fin 2) (Fin 2) ℝ :=
      fun I ↦ (I.length * (2 : ℝ) ^ (-|I.level| - 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : DyadicInterval → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    Nontrivial (Fin 2) ∧
      IsMatrixWeight W ∧
      (∀ I, (A I).PosDef) ∧
      IsMatrixCarlesonTestingFull W A ∧
      IsMatrixCarlesonEmbeddingFull W A ∧
      ¬ IsMatrixCarlesonTestingFull W B ∧
      ¬ IsMatrixCarlesonEmbeddingFull W B := by
  dsimp only
  have hW : IsMatrixWeight (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    ⟨measurable_const, locallyIntegrable_const 1, fun _ ↦ Matrix.PosDef.one⟩
  let A : DyadicInterval → Matrix (Fin 2) (Fin 2) ℝ :=
    fun I ↦ (I.length * (2 : ℝ) ^ (-|I.level| - 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA_pd : ∀ I, (A I).PosDef := fun I ↦
    Matrix.PosDef.one.smul (mul_pos I.length_pos (by positivity))
  have havg1 (K : DyadicInterval) :
      (⨍ x in K.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume) = 1 :=
    setAverage_const K.volume_toSet_pos.ne' K.volume_toSet_ne_top 1
  have htestA : HasMatrixCarlesonTestingFull
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) A 1 := by
    intro K
    rw [one_smul, havg1 K]
    refine DyadicInterval.posSemidef_testing_of_finset K
      (fun I ↦ by rw [havg1, Matrix.one_mul, Matrix.mul_one]; exact (hA_pd I.1).posSemidef)
      Matrix.PosDef.one.isHermitian fun s ↦ ?_
    have hLHS : (∑ I ∈ s, (⨍ x in I.1.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume) * A I.1 *
        (⨍ x in I.1.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume)) =
        (∑ I ∈ s, (I.1.length * (2 : ℝ) ^ (-|I.1.level| - 2))) • 1 := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun I _ ↦ by simp [A, havg1]
    rw [hLHS]
    simpa only [one_smul] using
      smul_le_smul_of_posSemidef (sum_dyadicScale_le_length K s) Matrix.PosSemidef.one
  have hisA_test : IsMatrixCarlesonTestingFull
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) A := ⟨1, one_pos, htestA⟩
  have hisA_emb : IsMatrixCarlesonEmbeddingFull
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) A :=
    (matrixCarlesonEmbeddingFull_iff_testing hW fun I ↦ (hA_pd I).posSemidef).mp hisA_test
  have hnotB_test : ¬ IsMatrixCarlesonTestingFull
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 1) := by
    rintro ⟨c, _, hc⟩
    obtain ⟨hsum, _⟩ := hc DyadicInterval.unit
    let seq : ℕ → {I : DyadicInterval // I.toSet ⊆ DyadicInterval.unit.toSet} :=
      fun n ↦ ⟨DyadicInterval.ofUnitDyadic ⟨n, 0, Nat.two_pow_pos n⟩, by
        rw [DyadicInterval.toSet_ofUnitDyadic, DyadicInterval.toSet_unit]
        exact UnitDyadic.toSet_subset_Ico _⟩
    have hseq_inj : Function.Injective seq := fun m n h ↦
      Int.ofNat.inj (congrArg (fun x ↦ x.1.level) h)
    have hcomp : Summable (fun _ : ℕ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      have hs := hsum.comp_injective hseq_inj
      simpa [Function.comp_def, havg1] using hs
    have hne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun h0 ↦
      one_ne_zero (congrFun (congrFun h0 0) 0)
    exact hne (tendsto_nhds_unique tendsto_const_nhds hcomp.tendsto_cofinite_zero)
  have hnotB_emb : ¬ IsMatrixCarlesonEmbeddingFull
      (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 1) :=
    fun he ↦ hnotB_test
      ((matrixCarlesonEmbeddingFull_iff_testing hW fun _ ↦ Matrix.PosSemidef.one).mpr he)
  exact ⟨inferInstance, hW, hA_pd, hisA_test, hisA_emb, hnotB_test, hnotB_emb⟩

private lemma noncommuting_matrix_pair_bounds :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
    M₁ * M₂ ≠ M₂ * M₁ ∧
      M₁.PosDef ∧ M₂.PosDef ∧
      1 ≤ M₁ ∧ M₁ ≤ (3 : ℝ) • 1 ∧
      1 ≤ M₂ ∧ M₂ ≤ (2 : ℝ) • 1 := by
  intro M₁ M₂
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![0, 0]]
  let X₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let Y₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 1]]
  have hne : M₁ * M₂ ≠ M₂ * M₁ := fun hEq ↦ by
    have h01 := congrFun (congrFun hEq 0) 1
    simp [M₁, M₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hM₁_eq : M₁ = 1 + X₁ᴴ * X₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₁, X₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hY₁_eq : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M₁ = Y₁ᴴ * Y₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₁, Y₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hM₂_eq : M₂ = 1 + X₂ᴴ * X₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₂, X₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hY₂_eq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - M₂ = Y₂ᴴ * Y₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₂, Y₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨hne,
    by rw [hM₁_eq]; exact
      Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X₁),
    by rw [hM₂_eq]; exact
      Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X₂),
    Matrix.le_iff.mpr (by rw [hM₁_eq, add_sub_cancel_left]; exact
      Matrix.posSemidef_conjTranspose_mul_self X₁),
    Matrix.le_iff.mpr (by rw [hY₁_eq]; exact Matrix.posSemidef_conjTranspose_mul_self Y₁),
    Matrix.le_iff.mpr (by rw [hM₂_eq, add_sub_cancel_left]; exact
      Matrix.posSemidef_conjTranspose_mul_self X₂),
    Matrix.le_iff.mpr (by rw [hY₂_eq]; exact Matrix.posSemidef_conjTranspose_mul_self Y₂)⟩

/-- Genuinely non-commuting `Fin 2` positive-definite witness for Culiuc--Treil's theorem:
the spatially varying non-commuting matrix weight
$W(x) = M_2 + \mathbf{1}_{[0, 1/2)}(x)(M_1 - M_2)$ (where $M_1 M_2 \neq M_2 M_1$) and the
non-scalar strictly positive-definite sequence $A_I = |I| \, 2^{-|\mathrm{level}(I)| - 2} M_2$
jointly satisfy `IsMatrixWeight W`, `W (1 / 4) * W (3 / 4) ≠ W (3 / 4) * W (1 / 4)`,
`HasMatrixCarlesonTestingFull W A 18`, `IsMatrixCarlesonTestingFull W A`, and
`IsMatrixCarlesonEmbeddingFull W A`. -/
theorem matrixCarlesonEmbedding_noncommuting_fin_two_witness :
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1]]
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ M₂ + (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ ↦ M₁ - M₂) x
    let A : DyadicInterval → Matrix (Fin 2) (Fin 2) ℝ :=
      fun I ↦ (I.length * (2 : ℝ) ^ (-|I.level| - 2)) • M₂
    W (1 / 4) * W (3 / 4) ≠ W (3 / 4) * W (1 / 4) ∧
      IsMatrixWeight W ∧
      (∀ I, (A I).PosDef) ∧
      HasMatrixCarlesonTestingFull W A 18 ∧
      IsMatrixCarlesonTestingFull W A ∧
      IsMatrixCarlesonEmbeddingFull W A := by
  intro M₁ M₂ W A
  have hbounds :
      M₁ * M₂ ≠ M₂ * M₁ ∧ M₁.PosDef ∧ M₂.PosDef ∧
        1 ≤ M₁ ∧ M₁ ≤ (3 : ℝ) • 1 ∧ 1 ≤ M₂ ∧ M₂ ≤ (2 : ℝ) • 1 :=
    noncommuting_matrix_pair_bounds
  obtain ⟨hM_ne, hM₁_pd, hM₂_pd, h1_M₁, hM₁_3, h1_M₂, hM₂_2⟩ := hbounds
  have hM₂_3 : M₂ ≤ (3 : ℝ) • 1 :=
    hM₂_2.trans (smul_le_smul_of_posSemidef (by norm_num) Matrix.PosSemidef.one)
  have hW_ne : W (1 / 4) * W (3 / 4) ≠ W (3 / 4) * W (1 / 4) := by
    have h14 : W (1 / 4) = M₁ := by
      dsimp only [W]
      rw [Set.indicator_of_mem (by norm_num : (1 / 4 : ℝ) ∈ Set.Ico 0 (1 / 2)), add_sub_cancel]
    have h34 : W (3 / 4) = M₂ := by
      dsimp only [W]
      rw [Set.indicator_of_notMem (by norm_num : (3 / 4 : ℝ) ∉ Set.Ico 0 (1 / 2)), add_zero]
    rwa [h14, h34]
  have hW_bounds (x : ℝ) : (W x).PosDef ∧ 1 ≤ W x ∧ W x ≤ (3 : ℝ) • 1 := by
    by_cases hx : x ∈ Set.Ico (0 : ℝ) (1 / 2)
    · have hWx : W x = M₁ := by dsimp only [W]; rw [Set.indicator_of_mem hx, add_sub_cancel]
      rw [hWx]; exact ⟨hM₁_pd, h1_M₁, hM₁_3⟩
    · have hWx : W x = M₂ := by dsimp only [W]; rw [Set.indicator_of_notMem hx, add_zero]
      rw [hWx]; exact ⟨hM₂_pd, h1_M₂, hM₂_3⟩
  have hW : IsMatrixWeight W :=
    ⟨measurable_const.add (measurable_const.indicator measurableSet_Ico),
      (locallyIntegrable_const M₂).add (((integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)))
          |>.locallyIntegrable),
      fun x ↦ (hW_bounds x).1⟩
  have hA_pd : ∀ I, (A I).PosDef := fun I ↦
    hM₂_pd.smul (mul_pos I.length_pos (zpow_pos (by norm_num) _))
  let avgW : DyadicInterval → Matrix (Fin 2) (Fin 2) ℝ := fun I ↦ ⨍ x in I.toSet, W x ∂volume
  have havgW_pd (I : DyadicInterval) : (avgW I).PosDef :=
    let hWI := hW.isMatrixWeightOn_dyadicInterval I
    Matrix.posDef_setAverage hWI.2.1 I.volume_toSet_pos I.volume_toSet_ne_top hWI.2.2
  have h1_avg (I : DyadicInterval) : 1 ≤ avgW I := by
    have hWI := hW.isMatrixWeightOn_dyadicInterval I
    have hc : IntegrableOn (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) I.toSet volume :=
      integrableOn_const I.volume_toSet_ne_top
    have hsub : avgW I - 1 = ⨍ x in I.toSet, (W x - 1) ∂volume := by
      calc avgW I - 1
          = (⨍ x in I.toSet, W x ∂volume) -
              ⨍ x in I.toSet, (1 : Matrix (Fin 2) (Fin 2) ℝ) ∂volume := by
            rw [setAverage_const I.volume_toSet_pos.ne' I.volume_toSet_ne_top 1]
        _ = ⨍ x in I.toSet, (W x - 1) ∂volume := by
            simp only [setAverage_eq, ← smul_sub, ← integral_sub hWI.2.1 hc]
    rw [Matrix.le_iff, hsub]
    exact Matrix.posSemidef_setAverage (hWI.2.1.sub hc)
      fun x _ ↦ Matrix.le_iff.mp (hW_bounds x).2.1
  have havg_3 (I : DyadicInterval) : avgW I ≤ (3 : ℝ) • 1 := by
    have hWI := hW.isMatrixWeightOn_dyadicInterval I
    have hc : IntegrableOn (fun _ ↦ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) I.toSet volume :=
      integrableOn_const I.volume_toSet_ne_top
    have hsub : (3 : ℝ) • 1 - avgW I = ⨍ x in I.toSet, ((3 : ℝ) • 1 - W x) ∂volume := by
      calc (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - avgW I
          = (⨍ x in I.toSet, ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∂volume) -
              ⨍ x in I.toSet, W x ∂volume := by
            rw [setAverage_const I.volume_toSet_pos.ne' I.volume_toSet_ne_top ((3 : ℝ) • 1)]
        _ = ⨍ x in I.toSet, ((3 : ℝ) • 1 - W x) ∂volume := by
            simp only [setAverage_eq, ← smul_sub, ← integral_sub hc hWI.2.1]
    rw [Matrix.le_iff, hsub]
    exact Matrix.posSemidef_setAverage (hc.sub hWI.2.1)
      fun x _ ↦ Matrix.le_iff.mp (hW_bounds x).2.2
  have hterm_le (I : DyadicInterval) :
      avgW I * A I * avgW I ≤
        ((18 : ℝ) * (I.length * (2 : ℝ) ^ (-|I.level| - 2))) • 1 := by
    have hM2_conj : avgW I * M₂ * avgW I ≤ (2 : ℝ) • (avgW I * avgW I) := by
      have hpsd := (Matrix.le_iff.mp hM₂_2).conjTranspose_mul_mul_same (avgW I)
      rw [(havgW_pd I).isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one] at hpsd
      exact Matrix.le_iff.mpr hpsd
    have h18 : avgW I * M₂ * avgW I ≤ (18 : ℝ) • 1 :=
      hM2_conj.trans <| (smul_le_smul_of_nonneg (by norm_num)
        (mul_self_le_sq_smul_one (by norm_num) (havgW_pd I).posSemidef (havg_3 I))).trans <|
        by norm_num [smul_smul]
    dsimp only [A]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    conv_rhs => rw [mul_comm (18 : ℝ), mul_smul]
    exact smul_le_smul_of_nonneg
      (mul_nonneg I.length_pos.le (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)) h18
  have htest18 : HasMatrixCarlesonTestingFull W A 18 := fun K ↦ by
    refine DyadicInterval.posSemidef_testing_of_finset K
      (fun I ↦ by
        simpa only [(havgW_pd I.1).isHermitian.eq] using
          (hA_pd I.1).posSemidef.conjTranspose_mul_mul_same (avgW I.1))
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (havgW_pd K).isHermitian.eq]) fun s ↦ ?_
    have hsum_dom : (∑ I ∈ s, avgW I.1 * A I.1 * avgW I.1) ≤
        ∑ I ∈ s, ((18 : ℝ) * (I.1.length * (2 : ℝ) ^ (-|I.1.level| - 2))) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
      exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun I _ ↦ Matrix.le_iff.mp (hterm_le I.1)
    have hsum_scale : (∑ I ∈ s, ((18 : ℝ) * (I.1.length * (2 : ℝ) ^ (-|I.1.level| - 2))) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ (K.length * 18) • 1 := by
      rw [← Finset.sum_smul, ← Finset.mul_sum]
      exact smul_le_smul_of_posSemidef (by linarith [sum_dyadicScale_le_length K s])
        Matrix.PosSemidef.one
    exact hsum_dom.trans (hsum_scale.trans (by
      rw [smul_smul]
      exact smul_le_smul_of_nonneg (mul_nonneg K.length_pos.le (by norm_num)) (h1_avg K)))
  have his_test : IsMatrixCarlesonTestingFull W A := ⟨18, by norm_num, htest18⟩
  exact ⟨hW_ne, hW, hA_pd, htest18, his_test,
    (matrixCarlesonEmbeddingFull_iff_testing hW fun I ↦ (hA_pd I).posSemidef).mp his_test⟩

end CarlesonEmbedding

end MeasureTheory
