module

public import PaperLib.AlgebraicGeometry.Arakelov.ClassGroup.Minkowski
public import PaperLib.AlgebraicGeometry.Arakelov.ThetaRiemannRoch

/-!
# Split Hermitian Vector Bundles, Slope Semistability, and Minkowski Small Sections

Following J.-B. Bost (*Duke Math. J.* **82** (1996), 21–70, §2.1 and §3.1), this module develops
the algebra, theta cohomology, slope semistability, Minkowski small-section bounds, and separating
$\mathbb{Q}$-witnesses for split Hermitian $\mathcal{O}_K$-vector bundles
$\overline{E} = \bigoplus_{i=0}^{r-1} \overline{\mathcal{O}_K(D_i)}$ (`HermitianSplitSheaf K r`)
over $\overline{\mathrm{Spec}(\mathcal{O}_K)}$.

## Main declarations

- `NumberField.HermitianSplitSheaf`, `NumberField.HermitianSplitSheaf.trivialBundle`,
  `NumberField.HermitianSplitSheaf.ofLine`, `NumberField.HermitianSplitSheaf.ofPair`,
  `NumberField.HermitianSplitSheaf.constBundle`, `NumberField.HermitianSplitSheaf.dualBundle`,
  `NumberField.HermitianSplitSheaf.canonicalDualBundle`,
  `NumberField.HermitianSplitSheaf.twistBy`, `NumberField.HermitianSplitSheaf.directSum`,
  `NumberField.HermitianSplitSheaf.detDivisor`, `NumberField.HermitianSplitSheaf.arakelovDegree`,
  `NumberField.HermitianSplitSheaf.arakelovSlope`: split Hermitian vector bundles, operations,
  determinant divisor, Arakelov degree, and Arakelov slope.
- `NumberField.HermitianSplitSheaf.arakelovDegree_eq_degree_detDivisor`,
  `NumberField.HermitianSplitSheaf.arakelovDegree_dualBundle`,
  `NumberField.HermitianSplitSheaf.arakelovDegree_twistBy`,
  `NumberField.HermitianSplitSheaf.arakelovSlope_twistBy`,
  `NumberField.HermitianSplitSheaf.arakelovDegree_directSum`,
  `NumberField.HermitianSplitSheaf.arakelovSlope_directSum`: degree/slope laws and see-saw
  identities.
- `NumberField.HermitianSplitSheaf.globalSections`,
  `NumberField.HermitianSplitSheaf.finite_globalSections`,
  `NumberField.HermitianSplitSheaf.natCard_globalSections`,
  `NumberField.HermitianSplitSheaf.thetaPartition`,
  `NumberField.HermitianSplitSheaf.log_thetaPartition_sub_log_canonicalDualBundle_thetaPartition`:
  global small sections, multiplicative cardinality, theta partition, and split Riemann–Roch.
- `NumberField.HermitianSplitSheaf.maxSummandSlope`,
  `NumberField.HermitianSplitSheaf.IsSplitSemistable`,
  `NumberField.HermitianSplitSheaf.arakelovSlope_le_maxSummandSlope`,
  `NumberField.HermitianSplitSheaf.isSplitSemistable_iff_forall_degree_eq`,
  `NumberField.HermitianSplitSheaf.exists_ne_zero_mem_globalSections_of_le_maxSummandSlope`,
  `NumberField.HermitianSplitSheaf.exists_ne_zero_mem_globalSections_of_le_arakelovSlope`:
  maximal summand slope, split semistability equivalences, and Minkowski small sections.
- `NumberField.HermitianSplitSheaf.semistablePrincipalRatBundle`,
  `NumberField.HermitianSplitSheaf.unstableBalancedRatBundle`,
  `NumberField.HermitianSplitSheaf.not_isSplitSemistable_unstableBalancedRatBundle`,
  `NumberField.HermitianSplitSheaf.globalSections_ofInfinite_neg_rat`: separating rank-$2$
  witnesses and threshold sharpness over $\mathbb{Q}$.
-/

@[expose] public section

open IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace NumberField

/-- A split Hermitian $\mathcal{O}_K$-vector bundle
$\overline{E} = \bigoplus_{i=0}^{r-1} \overline{\mathcal{O}_K(D_i)}$ of rank $r$ on
$\overline{\mathrm{Spec}(\mathcal{O}_K)}$ (Bost 1996, §2.1, §3.1). -/
@[ext]
structure HermitianSplitSheaf (K : Type*) [Field K] [NumberField K] (r : ℕ) where
  /-- The `r` Arakelov divisor summands defining the split Hermitian vector bundle. -/
  lineSummands : Fin r → ArakelovDivisor K

namespace HermitianSplitSheaf

/-- The rank-`r` trivial Hermitian split bundle $\overline{\mathcal{O}_K}^{\oplus r}$. -/
noncomputable def trivialBundle (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    HermitianSplitSheaf K r := ⟨0⟩

/-- Every `HermitianSplitSheaf K r` type is canonically inhabited by `trivialBundle K r`. -/
noncomputable instance instInhabited (K : Type*) [Field K] [NumberField K] (r : ℕ) :
    Inhabited (HermitianSplitSheaf K r) := ⟨trivialBundle K r⟩

/-- In rank `0`, `HermitianSplitSheaf K 0` is a subsingleton. -/
instance instSubsingletonZero (K : Type*) [Field K] [NumberField K] :
    Subsingleton (HermitianSplitSheaf K 0) :=
  ⟨fun _ _ ↦ HermitianSplitSheaf.ext (funext fun i ↦ Fin.elim0 i)⟩

/-- In positive rank `[NeZero r]`, `HermitianSplitSheaf K r` is nontrivial. -/
instance instNontrivial (K : Type*) [Field K] [NumberField K] (r : ℕ) [NeZero r] :
    Nontrivial (HermitianSplitSheaf K r) := by
  obtain ⟨D₁, D₂, hne⟩ := exists_pair_ne (ArakelovDivisor K)
  exact ⟨⟨fun _ ↦ D₁⟩, ⟨fun _ ↦ D₂⟩, fun h ↦ hne (congrFun (congrArg lineSummands h) 0)⟩

variable {K : Type*} [Field K] [NumberField K]

/-- Each summand of `trivialBundle K r` is `0`. -/
@[simp, grind =] lemma trivialBundle_lineSummands {r : ℕ} (i : Fin r) :
    (trivialBundle K r).lineSummands i = 0 := rfl

/-- The rank-`1` split Hermitian vector bundle $\overline{\mathcal{O}_K(D)}$. -/
def ofLine (D : ArakelovDivisor K) : HermitianSplitSheaf K 1 := ⟨fun _ ↦ D⟩

/-- Evaluating the unique summand of `ofLine D` returns `D`. -/
@[simp, grind =] lemma ofLine_lineSummands (D : ArakelovDivisor K) (i : Fin 1) :
    (ofLine D).lineSummands i = D := rfl

/-- The rank-`2` split Hermitian vector bundle $\overline{\mathcal{O}_K(D_1)} \oplus
\overline{\mathcal{O}_K(D_2)}$. -/
def ofPair (D₁ D₂ : ArakelovDivisor K) : HermitianSplitSheaf K 2 := ⟨![D₁, D₂]⟩

/-- The `0`-th summand of `ofPair D₁ D₂` is `D₁`. -/
@[simp, grind =] lemma ofPair_lineSummands_zero (D₁ D₂ : ArakelovDivisor K) :
    (ofPair D₁ D₂).lineSummands 0 = D₁ := rfl

/-- The `1`-st summand of `ofPair D₁ D₂` is `D₂`. -/
@[simp, grind =] lemma ofPair_lineSummands_one (D₁ D₂ : ArakelovDivisor K) :
    (ofPair D₁ D₂).lineSummands 1 = D₂ := rfl

/-- The isotypic rank-`r` split Hermitian vector bundle $\overline{\mathcal{O}_K(D)}^{\oplus r}$. -/
def constBundle (r : ℕ) (D : ArakelovDivisor K) : HermitianSplitSheaf K r := ⟨fun _ ↦ D⟩

/-- Every summand of `constBundle r D` equals `D`. -/
@[simp, grind =] lemma constBundle_lineSummands (r : ℕ) (D : ArakelovDivisor K) (i : Fin r) :
    (constBundle r D).lineSummands i = D := rfl

/-- `constBundle r 0` coincides with `trivialBundle K r`. -/
@[simp] lemma constBundle_zero (r : ℕ) :
    constBundle r (0 : ArakelovDivisor K) = trivialBundle K r :=
  HermitianSplitSheaf.ext (funext fun _ ↦ rfl)

/-- The dual split Hermitian vector bundle $\overline{E}^\vee$ with summands `-D_i`. -/
noncomputable def dualBundle {r : ℕ} (E : HermitianSplitSheaf K r) :
    HermitianSplitSheaf K r := ⟨fun i ↦ -E.lineSummands i⟩

/-- The `i`-th summand of `E.dualBundle` is `-E.lineSummands i`. -/
@[simp, grind =] lemma dualBundle_lineSummands {r : ℕ} (E : HermitianSplitSheaf K r) (i : Fin r) :
    E.dualBundle.lineSummands i = -E.lineSummands i := rfl

/-- Double-duality involution $(\overline{E}^\vee)^\vee = \overline{E}$. -/
@[simp] theorem dualBundle_dualBundle {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.dualBundle.dualBundle = E :=
  HermitianSplitSheaf.ext (funext fun i ↦ neg_neg (E.lineSummands i))

/-- The Serre / canonical dual bundle $\overline{E}^\vee \otimes \omega_K$ (`K_Ar - D_i`). -/
noncomputable def canonicalDualBundle {r : ℕ} (E : HermitianSplitSheaf K r) :
    HermitianSplitSheaf K r := ⟨fun i ↦ ArakelovDivisor.canonicalDivisor K - E.lineSummands i⟩

/-- The `i`-th summand of `E.canonicalDualBundle` is `canonicalDivisor K - E.lineSummands i`. -/
@[simp, grind =] lemma canonicalDualBundle_lineSummands {r : ℕ} (E : HermitianSplitSheaf K r)
    (i : Fin r) :
    E.canonicalDualBundle.lineSummands i =
      ArakelovDivisor.canonicalDivisor K - E.lineSummands i := rfl

/-- Serre duality involution $((\overline{E}^\vee \otimes \omega_K)^\vee \otimes \omega_K) =
\overline{E}$. -/
@[simp] theorem canonicalDualBundle_canonicalDualBundle {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.canonicalDualBundle.canonicalDualBundle = E :=
  HermitianSplitSheaf.ext (funext fun i ↦ sub_sub_cancel _ (E.lineSummands i))

/-- Tensor twist $\overline{E} \otimes \overline{\mathcal{O}_K(D)}$ by an Arakelov divisor `D`. -/
noncomputable def twistBy {r : ℕ} (E : HermitianSplitSheaf K r) (D : ArakelovDivisor K) :
    HermitianSplitSheaf K r := ⟨fun i ↦ E.lineSummands i + D⟩

/-- The `i`-th summand of `E.twistBy D` is `E.lineSummands i + D`. -/
@[simp, grind =] lemma twistBy_lineSummands {r : ℕ} (E : HermitianSplitSheaf K r)
    (D : ArakelovDivisor K) (i : Fin r) :
    (E.twistBy D).lineSummands i = E.lineSummands i + D := rfl

/-- Twisting by `0` acts as the identity on `HermitianSplitSheaf K r`. -/
@[simp] theorem twistBy_zero {r : ℕ} (E : HermitianSplitSheaf K r) : E.twistBy 0 = E :=
  HermitianSplitSheaf.ext (funext fun i ↦ add_zero (E.lineSummands i))

/-- Associativity of line-bundle twisting: `E.twistBy (D₁ + D₂) = (E.twistBy D₁).twistBy D₂`. -/
theorem twistBy_add {r : ℕ} (E : HermitianSplitSheaf K r) (D₁ D₂ : ArakelovDivisor K) :
    E.twistBy (D₁ + D₂) = (E.twistBy D₁).twistBy D₂ :=
  HermitianSplitSheaf.ext (funext fun i ↦ (add_assoc (E.lineSummands i) D₁ D₂).symm)

/-- `canonicalDualBundle` agrees with twisting `dualBundle` by `canonicalDivisor K`. -/
theorem canonicalDualBundle_eq_twistBy_dualBundle {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.canonicalDualBundle = E.dualBundle.twistBy (ArakelovDivisor.canonicalDivisor K) :=
  HermitianSplitSheaf.ext (funext fun i ↦ by
    change ArakelovDivisor.canonicalDivisor K - E.lineSummands i =
      -E.lineSummands i + ArakelovDivisor.canonicalDivisor K
    abel)

/-- Direct sum $\overline{E} \oplus \overline{F}$ of ranks `r` and `s` via `Fin.append`. -/
def directSum {r s : ℕ} (E : HermitianSplitSheaf K r) (F : HermitianSplitSheaf K s) :
    HermitianSplitSheaf K (r + s) := ⟨Fin.append E.lineSummands F.lineSummands⟩

/-- Left summand evaluation for `directSum` along `Fin.castAdd s`. -/
@[simp, grind =] lemma directSum_lineSummands_castAdd {r s : ℕ} (E : HermitianSplitSheaf K r)
    (F : HermitianSplitSheaf K s) (i : Fin r) :
    (E.directSum F).lineSummands (Fin.castAdd s i) = E.lineSummands i :=
  Fin.append_left E.lineSummands F.lineSummands i

/-- Right summand evaluation for `directSum` along `Fin.natAdd r`. -/
@[simp, grind =] lemma directSum_lineSummands_natAdd {r s : ℕ} (E : HermitianSplitSheaf K r)
    (F : HermitianSplitSheaf K s) (j : Fin s) :
    (E.directSum F).lineSummands (Fin.natAdd r j) = F.lineSummands j :=
  Fin.append_right E.lineSummands F.lineSummands j

/-! ### Determinant Divisor, Arakelov Degree, Slope, and See-Saw Law -/

/-- The determinant Arakelov divisor $\det(\overline{E}) := \sum_{i=0}^{r-1} D_i$. -/
noncomputable def detDivisor {r : ℕ} (E : HermitianSplitSheaf K r) : ArakelovDivisor K :=
  ∑ i, E.lineSummands i

/-- The Arakelov degree $\widehat{\deg}(\overline{E}) := \sum_{i=0}^{r-1} \widehat{\deg}(D_i)$. -/
noncomputable def arakelovDegree {r : ℕ} (E : HermitianSplitSheaf K r) : ℝ :=
  ∑ i, (E.lineSummands i).degree

/-- The Arakelov slope $\widehat{\mu}(\overline{E}) := \widehat{\deg}(\overline{E}) / r$. -/
noncomputable def arakelovSlope {r : ℕ} (E : HermitianSplitSheaf K r) : ℝ :=
  E.arakelovDegree / (r : ℝ)

/-- Determinant degree identity:
$\widehat{\deg}(\overline{E}) = \widehat{\deg}(\det \overline{E})$. -/
theorem arakelovDegree_eq_degree_detDivisor {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.arakelovDegree = E.detDivisor.degree :=
  (map_sum ArakelovDivisor.degree E.lineSummands Finset.univ).symm

/-- The determinant divisor of `trivialBundle K r` is `0`. -/
@[simp, grind =] lemma detDivisor_trivialBundle (r : ℕ) :
    (trivialBundle K r).detDivisor = 0 := by simp [detDivisor]

/-- The determinant divisor of `ofLine D` is `D`. -/
@[simp, grind =] lemma detDivisor_ofLine (D : ArakelovDivisor K) :
    (ofLine D).detDivisor = D := by simp [detDivisor]

/-- The determinant divisor of `E.canonicalDualBundle` is `r • K_Ar - E.detDivisor`. -/
@[simp, grind =] lemma detDivisor_canonicalDualBundle {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.canonicalDualBundle.detDivisor =
      r • ArakelovDivisor.canonicalDivisor K - E.detDivisor := by simp [detDivisor]

/-- Twisting `E` by `D` adds `r • D` to `E.detDivisor`. -/
@[simp, grind =] lemma detDivisor_twistBy {r : ℕ} (E : HermitianSplitSheaf K r)
    (D : ArakelovDivisor K) :
    (E.twistBy D).detDivisor = E.detDivisor + r • D := by simp [detDivisor, Finset.sum_add_distrib]

/-- Additivity of `detDivisor` across `directSum`. -/
@[simp, grind =] lemma detDivisor_directSum {r s : ℕ} (E : HermitianSplitSheaf K r)
    (F : HermitianSplitSheaf K s) :
    (E.directSum F).detDivisor = E.detDivisor + F.detDivisor := by
  rw [detDivisor, Fin.sum_univ_add]
  simp [detDivisor]

/-- The Arakelov degree of `trivialBundle K r` is `0`. -/
@[simp, grind =] lemma arakelovDegree_trivialBundle (r : ℕ) :
    (trivialBundle K r).arakelovDegree = 0 := by simp [arakelovDegree]

/-- The Arakelov degree of `ofLine D` is `D.degree`. -/
@[simp, grind =] lemma arakelovDegree_ofLine (D : ArakelovDivisor K) :
    (ofLine D).arakelovDegree = D.degree := by simp [arakelovDegree]

/-- The Arakelov degree of `ofPair D₁ D₂` is `D₁.degree + D₂.degree`. -/
@[simp, grind =] lemma arakelovDegree_ofPair (D₁ D₂ : ArakelovDivisor K) :
    (ofPair D₁ D₂).arakelovDegree = D₁.degree + D₂.degree := by
  simp [arakelovDegree, Fin.sum_univ_two]

/-- The Arakelov degree of `constBundle r D` is `(r : ℝ) * D.degree`. -/
@[simp, grind =] lemma arakelovDegree_constBundle (r : ℕ) (D : ArakelovDivisor K) :
    (constBundle r D).arakelovDegree = (r : ℝ) * D.degree := by simp [arakelovDegree]

/-- Dual bundle degree negation:
$\widehat{\deg}(\overline{E}^\vee) = -\widehat{\deg}(\overline{E})$. -/
@[simp, grind =] theorem arakelovDegree_dualBundle {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.dualBundle.arakelovDegree = -E.arakelovDegree := by
  simp [arakelovDegree, Finset.sum_neg_distrib]

/-- Canonical dual bundle degree formula:
$\widehat{\deg}(\overline{E}^\vee \otimes \omega_K) = 2 r g_K - \widehat{\deg}(\overline{E})$. -/
@[simp, grind =] theorem arakelovDegree_canonicalDualBundle {r : ℕ}
    (E : HermitianSplitSheaf K r) :
    E.canonicalDualBundle.arakelovDegree =
      2 * (r : ℝ) * arakelovGenus K - E.arakelovDegree := by
  rw [arakelovDegree_eq_degree_detDivisor, detDivisor_canonicalDualBundle, map_sub, map_nsmul,
    ArakelovDivisor.degree_canonicalDivisor_eq_two_mul_arakelovGenus,
    ← arakelovDegree_eq_degree_detDivisor, nsmul_eq_mul]
  ring

/-- Line-bundle twist degree law:
$\widehat{\deg}(\overline{E} \otimes \overline{\mathcal{O}_K(D)}) = \widehat{\deg}(\overline{E}) +
r \cdot \widehat{\deg}(D)$. -/
@[simp, grind =] theorem arakelovDegree_twistBy {r : ℕ} (E : HermitianSplitSheaf K r)
    (D : ArakelovDivisor K) :
    (E.twistBy D).arakelovDegree = E.arakelovDegree + (r : ℝ) * D.degree := by
  simp [arakelovDegree, Finset.sum_add_distrib]

/-- Direct-sum degree additivity:
$\widehat{\deg}(\overline{E} \oplus \overline{F}) = \widehat{\deg}(\overline{E}) +
\widehat{\deg}(\overline{F})$. -/
@[simp, grind =] theorem arakelovDegree_directSum {r s : ℕ} (E : HermitianSplitSheaf K r)
    (F : HermitianSplitSheaf K s) :
    (E.directSum F).arakelovDegree = E.arakelovDegree + F.arakelovDegree := by
  rw [arakelovDegree, Fin.sum_univ_add]
  simp [arakelovDegree]

/-- Unconditional rank-slope product identity `(r : ℝ) * E.arakelovSlope = E.arakelovDegree`. -/
@[simp] theorem mul_arakelovSlope {r : ℕ} (E : HermitianSplitSheaf K r) :
    (r : ℝ) * E.arakelovSlope = E.arakelovDegree := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [arakelovSlope, arakelovDegree]
  · rw [arakelovSlope, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr)]

/-- The Arakelov slope of `trivialBundle K r` is `0`. -/
@[simp, grind =] lemma arakelovSlope_trivialBundle (r : ℕ) :
    (trivialBundle K r).arakelovSlope = 0 := by simp [arakelovSlope]

/-- The Arakelov slope of `ofLine D` is `D.degree`. -/
@[simp, grind =] lemma arakelovSlope_ofLine (D : ArakelovDivisor K) :
    (ofLine D).arakelovSlope = D.degree := by simp [arakelovSlope]

/-- The Arakelov slope of `ofPair D₁ D₂` is `(D₁.degree + D₂.degree) / 2`. -/
@[simp, grind =] lemma arakelovSlope_ofPair (D₁ D₂ : ArakelovDivisor K) :
    (ofPair D₁ D₂).arakelovSlope = (D₁.degree + D₂.degree) / 2 := by simp [arakelovSlope]

/-- For `[NeZero r]`, the Arakelov slope of `constBundle r D` is `D.degree`. -/
@[simp, grind =] lemma arakelovSlope_constBundle {r : ℕ} [NeZero r] (D : ArakelovDivisor K) :
    (constBundle r D).arakelovSlope = D.degree := by
  rw [arakelovSlope, arakelovDegree_constBundle,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne r))]

/-- Dual bundle slope negation:
$\widehat{\mu}(\overline{E}^\vee) = -\widehat{\mu}(\overline{E})$. -/
@[simp, grind =] theorem arakelovSlope_dualBundle {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.dualBundle.arakelovSlope = -E.arakelovSlope := by
  rw [arakelovSlope, arakelovDegree_dualBundle, neg_div, ← arakelovSlope]

/-- Canonical dual bundle slope formula when `r ≠ 0`:
$\widehat{\mu}(\overline{E}^\vee \otimes \omega_K) = 2 g_K - \widehat{\mu}(\overline{E})$. -/
theorem arakelovSlope_canonicalDualBundle {r : ℕ} (E : HermitianSplitSheaf K r) (hr : r ≠ 0) :
    E.canonicalDualBundle.arakelovSlope = 2 * arakelovGenus K - E.arakelovSlope := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [arakelovSlope, arakelovDegree_canonicalDualBundle, sub_div, ← arakelovSlope]
  congr 1
  field_simp

/-- Line-bundle twist slope law when `r ≠ 0`:
$\widehat{\mu}(\overline{E} \otimes \overline{\mathcal{O}_K(D)}) = \widehat{\mu}(\overline{E}) +
\widehat{\deg}(D)$. -/
theorem arakelovSlope_twistBy {r : ℕ} (E : HermitianSplitSheaf K r) (D : ArakelovDivisor K)
    (hr : r ≠ 0) :
    (E.twistBy D).arakelovSlope = E.arakelovSlope + D.degree := by
  rw [arakelovSlope, arakelovDegree_twistBy, add_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hr), ← arakelovSlope]

/-- Typeclass `[NeZero r]` `@[simp]` form of `arakelovSlope_twistBy`. -/
@[simp, grind =] lemma arakelovSlope_twistBy_neZero {r : ℕ} [NeZero r]
    (E : HermitianSplitSheaf K r) (D : ArakelovDivisor K) :
    (E.twistBy D).arakelovSlope = E.arakelovSlope + D.degree :=
  arakelovSlope_twistBy E D (NeZero.ne r)

/-- **Convex-Combination See-Saw Identity**: for `r + s ≠ 0`, `(E.directSum F).arakelovSlope` is
the rank-weighted convex combination of `E.arakelovSlope` and `F.arakelovSlope`. -/
theorem arakelovSlope_directSum {r s : ℕ} (E : HermitianSplitSheaf K r)
    (F : HermitianSplitSheaf K s) (hrs : r + s ≠ 0) :
    (E.directSum F).arakelovSlope =
      ((r : ℝ) / ((r : ℝ) + (s : ℝ))) * E.arakelovSlope +
        ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * F.arakelovSlope := by
  have hrs' : (r : ℝ) + (s : ℝ) ≠ 0 := by exact_mod_cast hrs
  rw [arakelovSlope, arakelovDegree_directSum, Nat.cast_add, ← mul_arakelovSlope E,
    ← mul_arakelovSlope F]
  field_simp

private lemma directSum_weights_pos_and_sum {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) :
    0 < (r : ℝ) / ((r : ℝ) + (s : ℝ)) ∧ 0 < (s : ℝ) / ((r : ℝ) + (s : ℝ)) ∧
      (r : ℝ) / ((r : ℝ) + (s : ℝ)) + (s : ℝ) / ((r : ℝ) + (s : ℝ)) = 1 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  have hrs_pos : (0 : ℝ) < (r : ℝ) + (s : ℝ) := add_pos hr_pos hs_pos
  refine ⟨div_pos hr_pos hrs_pos, div_pos hs_pos hrs_pos, ?_⟩
  rw [← add_div, div_self hrs_pos.ne']

/-- Non-strict see-saw sandwich for `r ≠ 0` and `s ≠ 0`. -/
theorem arakelovSlope_directSum_seesaw {r s : ℕ} (E : HermitianSplitSheaf K r)
    (F : HermitianSplitSheaf K s) (hr : r ≠ 0) (hs : s ≠ 0) :
    min E.arakelovSlope F.arakelovSlope ≤ (E.directSum F).arakelovSlope ∧
      (E.directSum F).arakelovSlope ≤ max E.arakelovSlope F.arakelovSlope := by
  obtain ⟨hw₁, hw₂, hsum⟩ := directSum_weights_pos_and_sum hr hs
  rw [arakelovSlope_directSum E F (Nat.add_pos_left (Nat.pos_of_ne_zero hr) s).ne']
  refine ⟨?_, ?_⟩
  · calc min E.arakelovSlope F.arakelovSlope
        = ((r : ℝ) / ((r : ℝ) + (s : ℝ)) + (s : ℝ) / ((r : ℝ) + (s : ℝ))) *
            min E.arakelovSlope F.arakelovSlope := by rw [hsum, one_mul]
      _ ≤ ((r : ℝ) / ((r : ℝ) + (s : ℝ))) * E.arakelovSlope +
            ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * F.arakelovSlope := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hw₁.le)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hw₂.le)
  · calc ((r : ℝ) / ((r : ℝ) + (s : ℝ))) * E.arakelovSlope +
          ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * F.arakelovSlope
        ≤ ((r : ℝ) / ((r : ℝ) + (s : ℝ)) + (s : ℝ) / ((r : ℝ) + (s : ℝ))) *
            max E.arakelovSlope F.arakelovSlope := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hw₁.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hw₂.le)
      _ = max E.arakelovSlope F.arakelovSlope := by rw [hsum, one_mul]

/-- Strict see-saw sandwich when `r ≠ 0`, `s ≠ 0`, and `E.arakelovSlope < F.arakelovSlope`. -/
theorem arakelovSlope_directSum_strict_seesaw {r s : ℕ} (E : HermitianSplitSheaf K r)
    (F : HermitianSplitSheaf K s) (hr : r ≠ 0) (hs : s ≠ 0)
    (hlt : E.arakelovSlope < F.arakelovSlope) :
    E.arakelovSlope < (E.directSum F).arakelovSlope ∧
      (E.directSum F).arakelovSlope < F.arakelovSlope := by
  obtain ⟨hw₁, hw₂, hsum⟩ := directSum_weights_pos_and_sum hr hs
  rw [arakelovSlope_directSum E F (Nat.add_pos_left (Nat.pos_of_ne_zero hr) s).ne']
  refine ⟨?_, ?_⟩
  · calc E.arakelovSlope
        = ((r : ℝ) / ((r : ℝ) + (s : ℝ)) + (s : ℝ) / ((r : ℝ) + (s : ℝ))) * E.arakelovSlope := by
          rw [hsum, one_mul]
      _ < ((r : ℝ) / ((r : ℝ) + (s : ℝ))) * E.arakelovSlope +
            ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * F.arakelovSlope := by
          rw [add_mul]
          exact add_lt_add_right (mul_lt_mul_of_pos_left hlt hw₂) _
  · calc ((r : ℝ) / ((r : ℝ) + (s : ℝ))) * E.arakelovSlope +
          ((s : ℝ) / ((r : ℝ) + (s : ℝ))) * F.arakelovSlope
        < ((r : ℝ) / ((r : ℝ) + (s : ℝ)) + (s : ℝ) / ((r : ℝ) + (s : ℝ))) * F.arakelovSlope := by
          rw [add_mul]
          exact add_lt_add_left (mul_lt_mul_of_pos_left hlt hw₁) _
      _ = F.arakelovSlope := by rw [hsum, one_mul]

/-! ### Global Small Sections, Theta Partition Function, and Split Riemann–Roch -/

/-- The global small-section locus
$H^0_{\mathrm{Ar}}(\overline{E}) := \{s \in K^r \mid \forall i,\, s_i \in
H^0_{\mathrm{Ar}}(D_i)\}$. -/
def globalSections {r : ℕ} (E : HermitianSplitSheaf K r) : Set (Fin r → K) :=
  {s | ∀ i, s i ∈ (E.lineSummands i).globalSections}

/-- Coordinatewise membership criterion for `E.globalSections`. -/
@[simp, grind =] lemma mem_globalSections {r : ℕ} {E : HermitianSplitSheaf K r} {s : Fin r → K} :
    s ∈ E.globalSections ↔ ∀ i, s i ∈ (E.lineSummands i).globalSections := Iff.rfl

/-- Identification of `E.globalSections` with `Set.univ.pi`. -/
lemma globalSections_eq_univ_pi {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.globalSections = Set.univ.pi fun i ↦ (E.lineSummands i).globalSections := by
  ext s
  simp

/-- The zero section `0 : Fin r → K` belongs to `E.globalSections`. -/
theorem zero_mem_globalSections {r : ℕ} (E : HermitianSplitSheaf K r) :
    (0 : Fin r → K) ∈ E.globalSections := fun i ↦ (E.lineSummands i).zero_mem_globalSections

/-- Negation symmetry of `E.globalSections`: `s ∈ E.globalSections → -s ∈ E.globalSections`. -/
theorem neg_mem_globalSections {r : ℕ} {E : HermitianSplitSheaf K r} {s : Fin r → K}
    (hs : s ∈ E.globalSections) : -s ∈ E.globalSections := by
  intro i
  obtain ⟨hmem, harch⟩ := ArakelovDivisor.mem_globalSections.mp (hs i)
  refine ArakelovDivisor.mem_globalSections.mpr ⟨?_, fun w ↦ ?_⟩
  · rw [Pi.neg_apply, ← FractionalIdeal.mem_coeToSubmodule]
    exact Submodule.neg_mem _ (FractionalIdeal.mem_coeToSubmodule.mpr hmem)
  · rw [ArakelovDivisor.archNormAt_def, Pi.neg_apply, ← InfinitePlace.norm_embedding_eq, map_neg,
      _root_.norm_neg, InfinitePlace.norm_embedding_eq, ← ArakelovDivisor.archNormAt_def]
    exact harch w

/-- Finiteness of `E.globalSections` via `Set.Finite.pi`. -/
theorem finite_globalSections {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.globalSections.Finite := by
  rw [globalSections_eq_univ_pi]
  exact Set.Finite.pi fun i ↦ (E.lineSummands i).finite_globalSections

/-- Canonical bijection between `E.globalSections` and `∀ i, (E.lineSummands i).globalSections`. -/
def globalSectionsEquivPi {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.globalSections ≃ ∀ i : Fin r, (E.lineSummands i).globalSections where
  toFun s i := ⟨s.1 i, s.2 i⟩
  invFun f := ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

/-- Exact cardinality multiplicativity:
$\lvert H^0_{\mathrm{Ar}}(\overline{E}) \rvert = \prod_i \lvert H^0_{\mathrm{Ar}}(D_i) \rvert$. -/
theorem natCard_globalSections {r : ℕ} (E : HermitianSplitSheaf K r) :
    Nat.card E.globalSections = ∏ i, Nat.card (E.lineSummands i).globalSections := by
  rw [Nat.card_congr (globalSectionsEquivPi E), Nat.card_pi]

/-- Every split Hermitian vector bundle satisfies `1 ≤ Nat.card E.globalSections`. -/
theorem one_le_natCard_globalSections {r : ℕ} (E : HermitianSplitSheaf K r) :
    1 ≤ Nat.card E.globalSections := by
  rw [natCard_globalSections]
  exact Finset.one_le_prod fun i _ ↦ (E.lineSummands i).one_le_natCard_globalSections

/-- Multiplicativity of global small-section cardinality across `directSum`. -/
theorem natCard_globalSections_directSum {r s : ℕ} (E : HermitianSplitSheaf K r)
    (F : HermitianSplitSheaf K s) :
    Nat.card (E.directSum F).globalSections =
      Nat.card E.globalSections * Nat.card F.globalSections := by
  rw [natCard_globalSections, natCard_globalSections, natCard_globalSections, Fin.prod_univ_add]
  simp only [directSum_lineSummands_castAdd, directSum_lineSummands_natAdd]

/-- The Arakelov theta partition function $Z_\theta(\overline{E}) := \prod_{i=0}^{r-1} k^0(D_i)$. -/
noncomputable def thetaPartition {r : ℕ} (E : HermitianSplitSheaf K r) : ℝ :=
  ∏ i, (E.lineSummands i).thetaCount

/-- For `ofLine D`, `thetaPartition` equals `D.thetaCount`. -/
@[simp, grind =] lemma thetaPartition_ofLine (D : ArakelovDivisor K) :
    (ofLine D).thetaPartition = D.thetaCount := by simp [thetaPartition]

/-- For `constBundle r D`, `thetaPartition` equals `D.thetaCount ^ r`. -/
@[simp, grind =] lemma thetaPartition_constBundle (r : ℕ) (D : ArakelovDivisor K) :
    (constBundle r D).thetaPartition = D.thetaCount ^ r := by simp [thetaPartition]

/-- Multiplicativity of `thetaPartition` across `directSum`. -/
@[simp, grind =] lemma thetaPartition_directSum {r s : ℕ} (E : HermitianSplitSheaf K r)
    (F : HermitianSplitSheaf K s) :
    (E.directSum F).thetaPartition = E.thetaPartition * F.thetaPartition := by
  rw [thetaPartition, Fin.prod_univ_add]
  simp [thetaPartition]

/-- Unconditional lower bound `1 ≤ E.thetaPartition` for all `r : ℕ`. -/
theorem one_le_thetaPartition {r : ℕ} (E : HermitianSplitSheaf K r) :
    1 ≤ E.thetaPartition :=
  Finset.one_le_prod₀ fun i _ ↦ (E.lineSummands i).one_lt_thetaCount.le

/-- Strict positivity `0 < E.thetaPartition` for all `r : ℕ`. -/
theorem thetaPartition_pos {r : ℕ} (E : HermitianSplitSheaf K r) :
    0 < E.thetaPartition := zero_lt_one.trans_le E.one_le_thetaPartition

/-- Logarithmic decomposition $\log Z_\theta(\overline{E}) = \sum_i h^0_{\mathrm{Ar}}(D_i)$. -/
theorem log_thetaPartition_eq_sum_h0 {r : ℕ} (E : HermitianSplitSheaf K r) :
    Real.log E.thetaPartition = ∑ i, (E.lineSummands i).h0 := by
  rw [thetaPartition, Real.log_prod fun i _ ↦ (E.lineSummands i).thetaCount_pos.ne']
  exact Finset.sum_congr rfl fun i _ ↦ (E.lineSummands i).h0_def.symm

/-- Logarithmic decomposition $\log Z_\theta(\overline{E}^\vee \otimes \omega_K) =
\sum_i h^1_{\mathrm{Ar}}(D_i)$. -/
theorem log_canonicalDualBundle_thetaPartition_eq_sum_h1 {r : ℕ} (E : HermitianSplitSheaf K r) :
    Real.log E.canonicalDualBundle.thetaPartition = ∑ i, (E.lineSummands i).h1 := by
  rw [log_thetaPartition_eq_sum_h0]
  exact Finset.sum_congr rfl fun i _ ↦ (E.lineSummands i).h1_def.symm

/-- In positive rank `[NeZero r]`, `1 < E.thetaPartition`. -/
theorem one_lt_thetaPartition {r : ℕ} [NeZero r] (E : HermitianSplitSheaf K r) :
    1 < E.thetaPartition := by
  have hlog_pos : 0 < Real.log E.thetaPartition := by
    rw [log_thetaPartition_eq_sum_h0]
    exact Finset.sum_pos (fun i _ ↦ (E.lineSummands i).h0_pos) Finset.univ_nonempty
  rw [← Real.exp_log E.thetaPartition_pos]
  exact Real.one_lt_exp_iff.mpr hlog_pos

/-- Higher-rank discrete global section bound:
$\exp(-\pi r [K : \mathbb{Q}]) \cdot \lvert H^0_{\mathrm{Ar}}(\overline{E}) \rvert \le
Z_\theta(\overline{E})$. -/
theorem exp_neg_pi_mul_natCard_globalSections_le_thetaPartition {r : ℕ}
    (E : HermitianSplitSheaf K r) :
    Real.exp (-Real.pi * (r : ℝ) * (Module.finrank ℚ K : ℝ)) * (Nat.card E.globalSections : ℝ) ≤
      E.thetaPartition := by
  have hexp : Real.exp (-Real.pi * (r : ℝ) * (Module.finrank ℚ K : ℝ)) =
      ∏ _ : Fin r, Real.exp (-Real.pi * (Module.finrank ℚ K : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp, natCard_globalSections, Nat.cast_prod, ← Finset.prod_mul_distrib, thetaPartition]
  exact Finset.prod_le_prod₀
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
    (fun i _ ↦ (E.lineSummands i).exp_neg_pi_finrank_mul_natCard_globalSections_le_thetaCount)

/-- Logarithmic discrete global section bound:
$\log \lvert H^0_{\mathrm{Ar}}(\overline{E}) \rvert - \pi r [K : \mathbb{Q}] \le
\log Z_\theta(\overline{E})$. -/
theorem log_natCard_globalSections_sub_pi_le_log_thetaPartition {r : ℕ}
    (E : HermitianSplitSheaf K r) :
    Real.log (Nat.card E.globalSections : ℝ) - Real.pi * (r : ℝ) * (Module.finrank ℚ K : ℝ) ≤
      Real.log E.thetaPartition := by
  have hcard_pos : (0 : ℝ) < (Nat.card E.globalSections : ℝ) := by
    exact_mod_cast E.one_le_natCard_globalSections
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hcard_pos)
    (exp_neg_pi_mul_natCard_globalSections_le_thetaPartition E)
  rw [Real.log_mul (Real.exp_pos _).ne' hcard_pos.ne', Real.log_exp] at hlog
  linarith

/-- **Higher-Rank Split Poisson–Theta Transformation**:
$Z_\theta(\overline{E}) = \exp(\widehat{\deg}(\overline{E})) \lvert \Delta_K \rvert^{-r/2}
Z_\theta(\overline{E}^\vee \otimes \omega_K)$. -/
theorem thetaPartition_eq_exp_arakelovDegree_div_sqrt_discr_pow_mul {r : ℕ}
    (E : HermitianSplitSheaf K r) :
    E.thetaPartition =
      (Real.exp E.arakelovDegree / Real.sqrt |(NumberField.discr K : ℝ)| ^ r) *
        E.canonicalDualBundle.thetaPartition := by
  have hterm : E.thetaPartition =
      ∏ i, (Real.exp (E.lineSummands i).degree / Real.sqrt |(NumberField.discr K : ℝ)| *
        (E.canonicalDualBundle.lineSummands i).thetaCount) :=
    Finset.prod_congr rfl fun i _ ↦ (E.lineSummands i).thetaCount_eq_exp_degree_div_sqrt_discr_mul
  rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib, ← Real.exp_sum, ← arakelovDegree,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← thetaPartition]

/-- **Higher-Rank Split Arithmetic Riemann–Roch Theorem**:
$\log Z_\theta(\overline{E}) - \log Z_\theta(\overline{E}^\vee \otimes \omega_K) =
\widehat{\deg}(\overline{E}) - r \, g_K$. -/
theorem log_thetaPartition_sub_log_canonicalDualBundle_thetaPartition {r : ℕ}
    (E : HermitianSplitSheaf K r) :
    Real.log E.thetaPartition - Real.log E.canonicalDualBundle.thetaPartition =
      E.arakelovDegree - (r : ℝ) * arakelovGenus K := by
  rw [log_thetaPartition_eq_sum_h0, log_canonicalDualBundle_thetaPartition_eq_sum_h1,
    ← Finset.sum_sub_distrib]
  have hrr : (∑ i, ((E.lineSummands i).h0 - (E.lineSummands i).h1)) =
      ∑ i, ((E.lineSummands i).degree - arakelovGenus K) :=
    Finset.sum_congr rfl fun i _ ↦ (E.lineSummands i).h0_sub_h1
  rw [hrr, Finset.sum_sub_distrib, ← arakelovDegree, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-! ### Maximal Summand Slope, Split Semistability, Vanishing, and Minkowski Sections -/

/-- For `[NeZero r]`, the *maximal summand slope*
$\widehat{\mu}_{\max}(\overline{E}) := \max_{0 \le i < r} \widehat{\deg}(D_i)$. -/
noncomputable def maxSummandSlope {r : ℕ} [NeZero r] (E : HermitianSplitSheaf K r) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (E.lineSummands i).degree)

/-- A split Hermitian vector bundle is *split slope-semistable* if every summand line bundle has
Arakelov degree at most `E.arakelovSlope`. -/
def IsSplitSemistable {r : ℕ} (E : HermitianSplitSheaf K r) : Prop :=
  ∀ i, (E.lineSummands i).degree ≤ E.arakelovSlope

/-- Every summand degree `(E.lineSummands i).degree` is bounded above by `E.maxSummandSlope`. -/
theorem degree_lineSummands_le_maxSummandSlope {r : ℕ} [NeZero r] (E : HermitianSplitSheaf K r)
    (i : Fin r) :
    (E.lineSummands i).degree ≤ E.maxSummandSlope :=
  Finset.le_sup' (fun j ↦ (E.lineSummands j).degree) (Finset.mem_univ i)

/-- Universal upper-bound characterization of `E.maxSummandSlope`. -/
@[simp] theorem maxSummandSlope_le_iff {r : ℕ} [NeZero r] (E : HermitianSplitSheaf K r) (c : ℝ) :
    E.maxSummandSlope ≤ c ↔ ∀ i, (E.lineSummands i).degree ≤ c := by simp [maxSummandSlope]

/-- There exists an index `i : Fin r` attaining `E.maxSummandSlope`. -/
theorem exists_degree_lineSummands_eq_maxSummandSlope {r : ℕ} [NeZero r]
    (E : HermitianSplitSheaf K r) :
    ∃ i : Fin r, (E.lineSummands i).degree = E.maxSummandSlope := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin r ↦ (E.lineSummands j).degree)
  exact ⟨i, hi.symm⟩

/-- For `[NeZero r]`, the overall Arakelov slope never exceeds `E.maxSummandSlope`. -/
theorem arakelovSlope_le_maxSummandSlope {r : ℕ} [NeZero r] (E : HermitianSplitSheaf K r) :
    E.arakelovSlope ≤ E.maxSummandSlope := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  rw [arakelovSlope, div_le_iff₀ hr_pos, arakelovDegree]
  calc ∑ i : Fin r, (E.lineSummands i).degree
      ≤ ∑ _ : Fin r, E.maxSummandSlope :=
          Finset.sum_le_sum fun i _ ↦ E.degree_lineSummands_le_maxSummandSlope i
    _ = E.maxSummandSlope * (r : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Every nonempty coordinate subbundle `I : Finset (Fin r)` has slope at most
`E.maxSummandSlope`. -/
theorem subbundle_slope_le_maxSummandSlope {r : ℕ} [NeZero r] (E : HermitianSplitSheaf K r)
    {I : Finset (Fin r)} (hI : I.Nonempty) :
    (∑ i ∈ I, (E.lineSummands i).degree) / (I.card : ℝ) ≤ E.maxSummandSlope := by
  have hcard : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
  rw [div_le_iff₀ hcard]
  calc ∑ i ∈ I, (E.lineSummands i).degree
      ≤ ∑ _ ∈ I, E.maxSummandSlope :=
          Finset.sum_le_sum fun i _ ↦ E.degree_lineSummands_le_maxSummandSlope i
    _ = E.maxSummandSlope * (I.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For `[NeZero r]`, `(constBundle r D).maxSummandSlope = D.degree`. -/
@[simp, grind =] lemma maxSummandSlope_constBundle {r : ℕ} [NeZero r] (D : ArakelovDivisor K) :
    (constBundle r D).maxSummandSlope = D.degree :=
  le_antisymm ((maxSummandSlope_le_iff _ _).mpr fun _ ↦ le_rfl)
    (degree_lineSummands_le_maxSummandSlope (constBundle r D) 0)

/-- For `ofPair D₁ D₂`, `maxSummandSlope` equals `max D₁.degree D₂.degree`. -/
@[simp, grind =] lemma maxSummandSlope_ofPair (D₁ D₂ : ArakelovDivisor K) :
    (ofPair D₁ D₂).maxSummandSlope = max D₁.degree D₂.degree := by
  refine le_antisymm ((maxSummandSlope_le_iff _ _).mpr fun i ↦ ?_)
    (max_le (degree_lineSummands_le_maxSummandSlope (ofPair D₁ D₂) 0)
      (degree_lineSummands_le_maxSummandSlope (ofPair D₁ D₂) 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- `E.IsSplitSemistable` holds iff `E.maxSummandSlope ≤ E.arakelovSlope`. -/
theorem isSplitSemistable_iff_maxSummandSlope_le {r : ℕ} [NeZero r]
    (E : HermitianSplitSheaf K r) :
    E.IsSplitSemistable ↔ E.maxSummandSlope ≤ E.arakelovSlope :=
  (maxSummandSlope_le_iff E E.arakelovSlope).symm

/-- `E.IsSplitSemistable` holds iff `E.maxSummandSlope = E.arakelovSlope`. -/
theorem isSplitSemistable_iff_maxSummandSlope_eq {r : ℕ} [NeZero r]
    (E : HermitianSplitSheaf K r) :
    E.IsSplitSemistable ↔ E.maxSummandSlope = E.arakelovSlope := by
  rw [isSplitSemistable_iff_maxSummandSlope_le]
  exact ⟨fun h ↦ le_antisymm h E.arakelovSlope_le_maxSummandSlope, fun h ↦ h.le⟩

/-- `E.IsSplitSemistable` holds iff every summand has Arakelov degree equal to `E.arakelovSlope`. -/
theorem isSplitSemistable_iff_degree_eq_arakelovSlope {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.IsSplitSemistable ↔ ∀ i, (E.lineSummands i).degree = E.arakelovSlope := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ (h i).le⟩
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      0 ≤ E.arakelovSlope - (E.lineSummands j).degree := fun j _ ↦ sub_nonneg.mpr (h j)
  have hsum : (∑ j : Fin r, (E.arakelovSlope - (E.lineSummands j).degree)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_arakelovSlope, ← arakelovDegree, sub_self]
  linarith [(Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)]

/-- **Split Semistability Pairwise-Degree Equivalence**: `E.IsSplitSemistable` holds if and only if
all summand line bundles have equal Arakelov degree. -/
theorem isSplitSemistable_iff_forall_degree_eq {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.IsSplitSemistable ↔ ∀ i j, (E.lineSummands i).degree = (E.lineSummands j).degree := by
  rw [isSplitSemistable_iff_degree_eq_arakelovSlope]
  refine ⟨fun h i j ↦ (h i).trans (h j).symm, fun h i ↦ ?_⟩
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hdeg : E.arakelovDegree = (r : ℝ) * (E.lineSummands i).degree := by
    rw [arakelovDegree, Finset.sum_congr rfl fun j _ ↦ h j i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [arakelovSlope, hdeg, mul_div_cancel_left₀ _ hr]

/-- Coordinate-subbundle characterization of split semistability. -/
theorem isSplitSemistable_iff_subbundle_slope_le {r : ℕ} [NeZero r]
    (E : HermitianSplitSheaf K r) :
    E.IsSplitSemistable ↔
      ∀ I : Finset (Fin r), I.Nonempty →
        (∑ i ∈ I, (E.lineSummands i).degree) / (I.card : ℝ) ≤ E.arakelovSlope :=
  ⟨fun hss _ hI ↦
    (E.subbundle_slope_le_maxSummandSlope hI).trans
      ((isSplitSemistable_iff_maxSummandSlope_le E).mp hss),
    fun h i ↦ by simpa using h {i} (Finset.singleton_nonempty i)⟩

/-- The trivial bundle `trivialBundle K r` is unconditionally split slope-semistable. -/
theorem isSplitSemistable_trivialBundle (r : ℕ) : (trivialBundle K r).IsSplitSemistable :=
  (isSplitSemistable_iff_forall_degree_eq _).mpr fun _ _ ↦ rfl

/-- Every rank-`1` split bundle `ofLine D` is unconditionally split slope-semistable. -/
theorem isSplitSemistable_ofLine (D : ArakelovDivisor K) : (ofLine D).IsSplitSemistable :=
  (isSplitSemistable_iff_forall_degree_eq _).mpr fun _ _ ↦ rfl

/-- Every isotypic bundle `constBundle r D` is unconditionally split slope-semistable. -/
theorem isSplitSemistable_constBundle {r : ℕ} (D : ArakelovDivisor K) :
    (constBundle r D).IsSplitSemistable :=
  (isSplitSemistable_iff_forall_degree_eq _).mpr fun _ _ ↦ rfl

/-- `E.dualBundle` is split slope-semistable if and only if `E` is. -/
@[simp] theorem isSplitSemistable_dualBundle_iff {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.dualBundle.IsSplitSemistable ↔ E.IsSplitSemistable := by
  simp [isSplitSemistable_iff_forall_degree_eq]

/-- `E.canonicalDualBundle` is split slope-semistable if and only if `E` is. -/
@[simp] theorem isSplitSemistable_canonicalDualBundle_iff {r : ℕ} (E : HermitianSplitSheaf K r) :
    E.canonicalDualBundle.IsSplitSemistable ↔ E.IsSplitSemistable := by
  simp [isSplitSemistable_iff_forall_degree_eq]

/-- Line-bundle twists preserve and reflect split slope-semistability. -/
@[simp] theorem isSplitSemistable_twistBy_iff {r : ℕ} (E : HermitianSplitSheaf K r)
    (D : ArakelovDivisor K) : (E.twistBy D).IsSplitSemistable ↔ E.IsSplitSemistable := by
  simp [isSplitSemistable_iff_forall_degree_eq]

/-- Direct-sum semistability criterion: `E.directSum F` is split slope-semistable iff `E` and `F`
are split slope-semistable with equal Arakelov slopes. -/
theorem isSplitSemistable_directSum_iff {r s : ℕ} [NeZero r] [NeZero s]
    (E : HermitianSplitSheaf K r) (F : HermitianSplitSheaf K s) :
    (E.directSum F).IsSplitSemistable ↔
      E.IsSplitSemistable ∧ F.IsSplitSemistable ∧ E.arakelovSlope = F.arakelovSlope := by
  constructor
  · intro h
    have hall := (isSplitSemistable_iff_forall_degree_eq (E.directSum F)).mp h
    have hE := (isSplitSemistable_iff_forall_degree_eq E).mpr fun i₁ i₂ ↦ by
      simpa using hall (Fin.castAdd s i₁) (Fin.castAdd s i₂)
    have hF := (isSplitSemistable_iff_forall_degree_eq F).mpr fun j₁ j₂ ↦ by
      simpa using hall (Fin.natAdd r j₁) (Fin.natAdd r j₂)
    have h0 := hall (Fin.castAdd s 0) (Fin.natAdd r 0)
    simp only [directSum_lineSummands_castAdd, directSum_lineSummands_natAdd] at h0
    rw [((isSplitSemistable_iff_degree_eq_arakelovSlope E).mp hE 0),
      ((isSplitSemistable_iff_degree_eq_arakelovSlope F).mp hF 0)] at h0
    exact ⟨hE, hF, h0⟩
  · rintro ⟨hE, hF, hμ⟩
    refine (isSplitSemistable_iff_forall_degree_eq (E.directSum F)).mpr fun k₁ k₂ ↦ ?_
    have hk : ∀ k : Fin (r + s),
        ((E.directSum F).lineSummands k).degree = E.arakelovSlope := fun k ↦
      Fin.addCases
        (fun i ↦ by
          rw [directSum_lineSummands_castAdd]
          exact (isSplitSemistable_iff_degree_eq_arakelovSlope E).mp hE i)
        (fun j ↦ by
          rw [directSum_lineSummands_natAdd, hμ]
          exact (isSplitSemistable_iff_degree_eq_arakelovSlope F).mp hF j) k
    rw [hk k₁, hk k₂]

/-- Negative-degree vanishing: if every summand divisor has strictly negative Arakelov degree, then
`E.globalSections = {0}`. -/
theorem globalSections_eq_singleton_zero_of_forall_degree_neg {r : ℕ}
    {E : HermitianSplitSheaf K r} (h : ∀ i, (E.lineSummands i).degree < 0) :
    E.globalSections = {0} := by
  ext s
  rw [Set.mem_singleton_iff]
  refine ⟨fun hs ↦ funext fun i ↦ ?_, fun hs ↦ hs ▸ E.zero_mem_globalSections⟩
  have hi := hs i
  rwa [ArakelovDivisor.globalSections_eq_singleton_zero_of_degree_neg (h i),
    Set.mem_singleton_iff] at hi

/-- Maximal-slope vanishing: for `[NeZero r]`, `E.maxSummandSlope < 0 → E.globalSections = {0}`. -/
theorem globalSections_eq_singleton_zero_of_maxSummandSlope_neg {r : ℕ} [NeZero r]
    {E : HermitianSplitSheaf K r} (h : E.maxSummandSlope < 0) :
    E.globalSections = {0} :=
  globalSections_eq_singleton_zero_of_forall_degree_neg fun i ↦
    (E.degree_lineSummands_le_maxSummandSlope i).trans_lt h

/-- Bogomolov-type vanishing for split slope-semistable bundles of negative slope. -/
theorem IsSplitSemistable.globalSections_eq_singleton_zero_of_arakelovSlope_neg {r : ℕ} [NeZero r]
    {E : HermitianSplitSheaf K r} (hss : E.IsSplitSemistable) (hμ : E.arakelovSlope < 0) :
    E.globalSections = {0} :=
  globalSections_eq_singleton_zero_of_maxSummandSlope_neg
    (((isSplitSemistable_iff_maxSummandSlope_le E).mp hss).trans_lt hμ)

/-- **Minkowski Nonzero Global Small-Section Theorem (Maximal Summand Slope Form)**: if
$\frac{1}{2}\log \lvert \Delta_K \rvert + r_2 \log(2/\pi) \le \widehat{\mu}_{\max}(\overline{E})$,
then $\overline{E}$ admits a nonzero global small section. -/
theorem exists_ne_zero_mem_globalSections_of_le_maxSummandSlope {r : ℕ} [NeZero r]
    {E : HermitianSplitSheaf K r}
    (h : (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
      (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) ≤ E.maxSummandSlope) :
    ∃ s ∈ E.globalSections, s ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := E.exists_degree_lineSummands_eq_maxSummandSlope
  rw [← hi₀] at h
  obtain ⟨f, hf⟩ := ArakelovDivisor.exists_unit_mem_globalSections_of_le_degree h
  refine ⟨Pi.single i₀ (f : K), fun j ↦ ?_, fun h0 ↦ f.ne_zero ?_⟩
  · rcases eq_or_ne j i₀ with rfl | hj
    · simpa using hf
    · rw [Pi.single_eq_of_ne hj]
      exact (E.lineSummands j).zero_mem_globalSections
  · have eval_i₀ := congrFun h0 i₀
    simp at eval_i₀

/-- **Minkowski Nonzero Global Small-Section Theorem (Overall Slope Form)**: if
$\frac{1}{2}\log \lvert \Delta_K \rvert + r_2 \log(2/\pi) \le \widehat{\mu}(\overline{E})$, then
$\overline{E}$ admits a nonzero global small section. -/
theorem exists_ne_zero_mem_globalSections_of_le_arakelovSlope {r : ℕ} [NeZero r]
    {E : HermitianSplitSheaf K r}
    (h : (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
      (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) ≤ E.arakelovSlope) :
    ∃ s ∈ E.globalSections, s ≠ 0 :=
  exists_ne_zero_mem_globalSections_of_le_maxSummandSlope
    (h.trans E.arakelovSlope_le_maxSummandSlope)

private lemma minkowski_threshold_le_arakelovGenus :
    (1 / 2 : ℝ) * Real.log |(NumberField.discr K : ℝ)| +
      (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) ≤ arakelovGenus K := by
  have hlog : Real.log (2 / Real.pi) ≤ 0 :=
    Real.log_nonpos (div_nonneg zero_le_two Real.pi_pos.le)
      ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
  have hmul : (InfinitePlace.nrComplexPlaces K : ℝ) * Real.log (2 / Real.pi) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog
  rw [arakelovGenus_def]
  linarith

/-- Arithmetic-genus nonzero section bound (overall slope form, Bost 1996 §3.1). -/
theorem exists_ne_zero_mem_globalSections_of_arakelovGenus_le {r : ℕ} [NeZero r]
    {E : HermitianSplitSheaf K r} (h : arakelovGenus K ≤ E.arakelovSlope) :
    ∃ s ∈ E.globalSections, s ≠ 0 :=
  exists_ne_zero_mem_globalSections_of_le_maxSummandSlope
    (minkowski_threshold_le_arakelovGenus.trans (h.trans E.arakelovSlope_le_maxSummandSlope))

end HermitianSplitSheaf

namespace HermitianSplitSheaf

/-! ### Separating Rank-2 Witnesses and Threshold Sharpness over `ℚ` -/

private lemma degree_ofInfinite_const_rat (c : ℝ) :
    (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c).degree = c := by
  rw [ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq, Module.finrank_self, Nat.cast_one, one_mul]

/-- Explicit rank-`2` split semistable bundle over `ℚ` with distinct summands `(0, div(2))`. -/
noncomputable def semistablePrincipalRatBundle : HermitianSplitSheaf ℚ 2 :=
  ofPair 0 (ArakelovDivisor.principalDivisor (Units.mk0 (2 : ℚ) (by norm_num)))

/-- The two summand divisors of `semistablePrincipalRatBundle` are distinct (`0 ≠ div(2)`). -/
theorem semistablePrincipalRatBundle_lineSummands_ne :
    semistablePrincipalRatBundle.lineSummands 0 ≠ semistablePrincipalRatBundle.lineSummands 1 := by
  intro h
  have hinf := congrFun (congrArg ArakelovDivisor.infPart h.symm) Rat.infinitePlace
  simp only [semistablePrincipalRatBundle, ofPair_lineSummands_zero, ofPair_lineSummands_one,
    ArakelovDivisor.principalDivisor_infPart_apply, ArakelovDivisor.zero_infPart, Pi.zero_apply,
    Units.val_mk0, Rat.infinitePlace_apply] at hinf
  norm_num at hinf

/-- `semistablePrincipalRatBundle` has Arakelov slope `0`. -/
@[simp] theorem arakelovSlope_semistablePrincipalRatBundle :
    semistablePrincipalRatBundle.arakelovSlope = 0 := by simp [semistablePrincipalRatBundle]

/-- `semistablePrincipalRatBundle` is split slope-semistable over `ℚ`. -/
theorem isSplitSemistable_semistablePrincipalRatBundle :
    semistablePrincipalRatBundle.IsSplitSemistable := by
  refine (isSplitSemistable_iff_degree_eq_arakelovSlope _).mpr fun i ↦ ?_
  fin_cases i
  · simp [semistablePrincipalRatBundle]
  · simp [semistablePrincipalRatBundle]

/-- `semistablePrincipalRatBundle` admits a nonzero global small section over `ℚ`. -/
theorem exists_ne_zero_mem_globalSections_semistablePrincipalRatBundle :
    ∃ s ∈ semistablePrincipalRatBundle.globalSections, s ≠ 0 :=
  exists_ne_zero_mem_globalSections_of_arakelovGenus_le (by simp)

/-- Explicit rank-`2` balanced *unstable* split bundle `(D, -D)` over `ℚ` (`D = ofInfinite 1`). -/
noncomputable def unstableBalancedRatBundle : HermitianSplitSheaf ℚ 2 :=
  ofPair (ArakelovDivisor.ofInfinite fun _ ↦ 1) (-ArakelovDivisor.ofInfinite fun _ ↦ 1)

/-- `unstableBalancedRatBundle` has Arakelov degree `0`. -/
@[simp] theorem arakelovDegree_unstableBalancedRatBundle :
    unstableBalancedRatBundle.arakelovDegree = 0 := by simp [unstableBalancedRatBundle]

/-- `unstableBalancedRatBundle` has overall Arakelov slope `0`. -/
@[simp] theorem arakelovSlope_unstableBalancedRatBundle :
    unstableBalancedRatBundle.arakelovSlope = 0 := by simp [unstableBalancedRatBundle]

/-- `unstableBalancedRatBundle` has maximal summand slope `1 > 0`. -/
@[simp] theorem maxSummandSlope_unstableBalancedRatBundle :
    unstableBalancedRatBundle.maxSummandSlope = 1 := by
  rw [unstableBalancedRatBundle, maxSummandSlope_ofPair, map_neg, degree_ofInfinite_const_rat]
  norm_num

/-- `unstableBalancedRatBundle` is *not* split slope-semistable. -/
theorem not_isSplitSemistable_unstableBalancedRatBundle :
    ¬ unstableBalancedRatBundle.IsSplitSemistable := by
  rw [isSplitSemistable_iff_maxSummandSlope_eq, maxSummandSlope_unstableBalancedRatBundle,
    arakelovSlope_unstableBalancedRatBundle]
  norm_num

/-- Every `s ∈ unstableBalancedRatBundle.globalSections` vanishes in its second coordinate. -/
theorem snd_eq_zero_of_mem_globalSections_unstableBalancedRatBundle {s : Fin 2 → ℚ}
    (hs : s ∈ unstableBalancedRatBundle.globalSections) : s 1 = 0 := by
  have hs1 := hs 1
  have hneg : (unstableBalancedRatBundle.lineSummands 1).degree < 0 := by
    rw [unstableBalancedRatBundle, ofPair_lineSummands_one, map_neg, degree_ofInfinite_const_rat]
    norm_num
  rwa [ArakelovDivisor.globalSections_eq_singleton_zero_of_degree_neg hneg,
    Set.mem_singleton_iff] at hs1

/-- The destabilizing section `![1, 0]` belongs to `unstableBalancedRatBundle.globalSections`. -/
theorem pair_one_zero_mem_globalSections_unstableBalancedRatBundle :
    (![1, 0] : Fin 2 → ℚ) ∈ unstableBalancedRatBundle.globalSections := fun i ↦ by
  fin_cases i
  · change (1 : ℚ) ∈ (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ (1 : ℝ)).globalSections
    refine ArakelovDivisor.mem_globalSections.mpr ⟨by simp, fun w ↦ ?_⟩
    rw [ArakelovDivisor.archNormAt_def, ArakelovDivisor.ofInfinite_infPart, map_one, one_mul]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · exact (unstableBalancedRatBundle.lineSummands 1).zero_mem_globalSections

/-- `unstableBalancedRatBundle` admits a nonzero global small section over `ℚ`. -/
theorem exists_ne_zero_mem_globalSections_unstableBalancedRatBundle :
    ∃ s ∈ unstableBalancedRatBundle.globalSections, s ≠ 0 :=
  exists_ne_zero_mem_globalSections_of_le_maxSummandSlope (by simp)

/-- Over `ℚ`, every nonempty `E` with `0 ≤ E.maxSummandSlope` admits a nonzero small section. -/
theorem exists_ne_zero_mem_globalSections_rat_of_nonneg_maxSummandSlope {r : ℕ} [NeZero r]
    {E : HermitianSplitSheaf ℚ r} (h : 0 ≤ E.maxSummandSlope) :
    ∃ s ∈ E.globalSections, s ≠ 0 :=
  exists_ne_zero_mem_globalSections_of_le_maxSummandSlope (by simpa using h)

/-- Sharpness over `ℚ`: strictly negative archimedean weights force `globalSections = {0}`. -/
theorem globalSections_ofInfinite_neg_rat {r : ℕ} {c : Fin r → ℝ} (hc : ∀ i, c i < 0) :
    (⟨fun i ↦ ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ c i⟩ :
      HermitianSplitSheaf ℚ r).globalSections = {0} :=
  globalSections_eq_singleton_zero_of_forall_degree_neg fun i ↦ by
    simpa [degree_ofInfinite_const_rat] using hc i

/-- Arbitrarily-small-gap sharpness over `ℚ` for constant archimedean weight `-ε` (`ε > 0`). -/
theorem globalSections_constBundle_neg_rat (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (constBundle r (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ -ε)).globalSections =
      {0} :=
  globalSections_ofInfinite_neg_rat fun _ ↦ neg_lt_zero.mpr hε

/-- Closed rank-`2` negative-weight witness over `ℚ` with archimedean weight `-1` per summand. -/
noncomputable def negOneRatBundle : HermitianSplitSheaf ℚ 2 :=
  constBundle 2 (ArakelovDivisor.ofInfinite fun _ ↦ -1)

/-- `negOneRatBundle` is split slope-semistable. -/
theorem isSplitSemistable_negOneRatBundle : negOneRatBundle.IsSplitSemistable :=
  isSplitSemistable_constBundle _

/-- `negOneRatBundle` has Arakelov slope `-1`. -/
@[simp] theorem arakelovSlope_negOneRatBundle : negOneRatBundle.arakelovSlope = -1 := by
  rw [negOneRatBundle, arakelovSlope_constBundle, degree_ofInfinite_const_rat]

/-- Closed witness of vanishing small sections over `ℚ`: `negOneRatBundle.globalSections = {0}`. -/
@[simp] theorem globalSections_negOneRatBundle : negOneRatBundle.globalSections = {0} :=
  globalSections_constBundle_neg_rat 2 zero_lt_one

end HermitianSplitSheaf

end NumberField
