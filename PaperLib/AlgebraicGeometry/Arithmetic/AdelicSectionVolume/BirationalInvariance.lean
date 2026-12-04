module

public import PaperLib.AlgebraicGeometry.Arithmetic.AdelicSectionVolume.ArithmeticVolumeHomogeneity

/-!
# Birational Invariance of Arithmetic Volume

This module establishes the birational invariance of the arithmetic volume
$\widehat{\mathrm{vol}}(d, R)$ on adelic graded section rings (Moriwaki, *Continuity of volumes
on arithmetic varieties*, J. Algebraic Geom. 2009; Yuan, *Big line bundles over arithmetic
varieties*, Invent. Math. 2008; Chen, *Arithmetic Fujita approximation*, Ann. Sci. Éc. Norm.
Supér. 2010):

1. **Birational Pullback Morphisms** (`BirationalPullbackMorphism`): isometric graded ring
   embeddings $\varphi : R_1 \hookrightarrow R_2$ modelling pullback of global sections along a
   birational morphism $\pi : X\x27 \to X$ with $\overline{L}\x27 = \pi^* \overline{L}$.
2. **Surjective Birational Invariance** (`ennrealArakelovVol_eq_of_surjective`,
   `arakelovVol_eq_of_surjective`): Zariski-main-theorem case with zero rank hypotheses.
3. **Conductor-Multiplier Birational Invariance** (`HasConductorMultiplier`,
   `ennrealArakelovVol_eq_of_conductorMultiplier`, `arakelovVol_eq_of_conductorMultiplier`):
   invariance under an effective exceptional conductor multiplier
   $c \cdot R_{2,m} \subseteq \varphi(R_{1, m+k_0})$.
4. **Bounded-Conductor-Index Birational Invariance** (`HasBoundedConductorIndex`,
   `ennrealArakelovVol_eq_of_boundedConductorIndex`, `arakelovVol_eq_of_boundedConductorIndex`):
   invariance under subexponential quotient index $\log [R_{2,m} : \varphi(R_{1,m})] = o(m^{d+1})$.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace PaperLib.AlgebraicGeometry.AdelicSectionVolume

section BirationalInvariance

variable {A B : Type*} [CommRing A] [CommRing B]

/-- An isometric graded ring embedding $\varphi : R_1 \hookrightarrow R_2$ between adelic graded
section rings, modelling the pullback $\pi^* : H^0(X, mL) \hookrightarrow H^0(X', m\pi^* L)$
along a birational morphism $\pi : X' \to X$ equipped with the pullback continuous metric
$\pi^* \|\cdot\|$. -/
structure BirationalPullbackMorphism
    (R₁ : AdelicGradedSectionRing A) (R₂ : AdelicGradedSectionRing B) where
  /-- Underlying ring homomorphism $A \to B$. -/
  ringHom : A →+* B
  /-- Injectivity of the ring homomorphism. -/
  injective : Function.Injective ringHom
  /-- Preservation of graded section pieces. -/
  maps_sections : ∀ (m : ℕ) (s : A), s ∈ R₁.sections m → ringHom s ∈ R₂.sections m
  /-- Isometric preservation of supremum norms on each graded piece. -/
  norm_eq : ∀ (m : ℕ) (s : A), s ∈ R₁.sections m → R₂.supNorm m (ringHom s) = R₁.supNorm m s

namespace BirationalPullbackMorphism

/-- Every `BirationalPullbackMorphism` induces a `GradedNormedEmbedding`. -/
def toGradedNormedEmbedding {R₁ : AdelicGradedSectionRing A} {R₂ : AdelicGradedSectionRing B}
    (φ : BirationalPullbackMorphism R₁ R₂) : GradedNormedEmbedding R₁ R₂ where
  map m :=
    { toFun := fun s ↦ ⟨φ.ringHom s.1, φ.maps_sections m s.1 s.2⟩
      map_zero' := Subtype.ext (map_zero φ.ringHom)
      map_add' := fun x y ↦ Subtype.ext (map_add φ.ringHom x.1 y.1) }
  injective _ _ _ hxy := Subtype.ext (φ.injective (congrArg Subtype.val hxy))
  norm_le m s := le_of_eq (φ.norm_eq m s.1 s.2)

@[simp]
theorem toGradedNormedEmbedding_apply {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂) (m : ℕ)
    (s : R₁.sections m) :
    ((φ.toGradedNormedEmbedding.map m s : R₂.sections m) : B) = φ.ringHom s.1 := by
  rfl

end BirationalPullbackMorphism

/-- Monotonicity of arithmetic volume under a birational pullback morphism. -/
theorem ennrealArakelovVol_le_of_birationalPullback (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂) :
    ennrealArakelovVol d R₁ ≤ ennrealArakelovVol d R₂ :=
  ennrealArakelovVol_mono_of_embedding d φ.toGradedNormedEmbedding

theorem arakelovVol_le_of_birationalPullback (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂)
    (hfin : ennrealArakelovVol d R₂ ≠ ⊤) :
    arakelovVol d R₁ ≤ arakelovVol d R₂ :=
  arakelovVol_mono_of_embedding d φ.toGradedNormedEmbedding hfin

/-- **Exact Surjective Birational Invariance** (Zariski's Main Theorem case): if $\varphi$ is
surjective on every graded piece $R_{1,m} \to R_{2,m}$, then $R_1$ and $R_2$ have identical
arithmetic volume without any finiteness or rank hypotheses. -/
theorem ennrealArakelovVol_eq_of_surjective (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂)
    (hsurj : ∀ (m : ℕ) (s : B), s ∈ R₂.sections m → ∃ t ∈ R₁.sections m, φ.ringHom t = s) :
    ennrealArakelovVol d R₂ = ennrealArakelovVol d R₁ := by
  have hlog : ∀ m : ℕ, R₂.smallSectionLogCount m = R₁.smallSectionLogCount m := by
    intro m
    simp only [AdelicGradedSectionRing.smallSectionLogCount_def]
    congr 1
    have himg : φ.ringHom '' R₁.smallSections m = R₂.smallSections m := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [AdelicGradedSectionRing.mem_smallSections_iff] at hx ⊢
        exact ⟨φ.maps_sections m x hx.1, by rw [φ.norm_eq m x hx.1]; exact hx.2⟩
      · intro hy
        rw [AdelicGradedSectionRing.mem_smallSections_iff] at hy
        obtain ⟨x, hx_mem, hx_eq⟩ := hsurj m y hy.1
        refine ⟨x, ?_, hx_eq⟩
        rw [AdelicGradedSectionRing.mem_smallSections_iff]
        refine ⟨hx_mem, ?_⟩
        rw [← φ.norm_eq m x hx_mem, hx_eq]
        exact hy.2
    rw [← himg, Set.ncard_image_of_injective _ φ.injective]
  simp only [ennrealArakelovVol_def, hlog]

theorem arakelovVol_eq_of_surjective (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂)
    (hsurj : ∀ (m : ℕ) (s : B), s ∈ R₂.sections m → ∃ t ∈ R₁.sections m, φ.ringHom t = s) :
    arakelovVol d R₂ = arakelovVol d R₁ := by
  rw [arakelovVol_def, arakelovVol_def, ennrealArakelovVol_eq_of_surjective d φ hsurj]

/-- Conductor-multiplier hypothesis on a birational pullback $\varphi : R_1 \hookrightarrow R_2$:
there exists a non-zero-divisor $c \in R_{2, k_0}$ (an effective exceptional conductor section)
such that $c \cdot R_{2, m} \subseteq \varphi(R_{1, m + k_0})$ for all $m \in \mathbb{N}$. -/
def HasConductorMultiplier {R₁ : AdelicGradedSectionRing A} {R₂ : AdelicGradedSectionRing B}
    (φ : BirationalPullbackMorphism R₁ R₂) : Prop :=
  ∃ (k₀ : ℕ) (c : B),
    c ∈ R₂.sections k₀ ∧
    (∀ x y : B, c * x = c * y → x = y) ∧
    ∀ (m : ℕ) (s : B), s ∈ R₂.sections m → ∃ t ∈ R₁.sections (m + k₀), φ.ringHom t = c * s

theorem hasConductorMultiplier_iff {R₁ : AdelicGradedSectionRing A} {R₂ : AdelicGradedSectionRing B}
    (φ : BirationalPullbackMorphism R₁ R₂) :
    HasConductorMultiplier φ ↔
      ∃ (k₀ : ℕ) (c : B),
        c ∈ R₂.sections k₀ ∧
        (∀ x y : B, c * x = c * y → x = y) ∧
        ∀ (m : ℕ) (s : B), s ∈ R₂.sections m →
          ∃ t ∈ R₁.sections (m + k₀), φ.ringHom t = c * s := by
  rfl

/-- Bounded-conductor-index hypothesis on a birational pullback $\varphi : R_1 \hookrightarrow R_2$:
the index $[R_{2,m} : \varphi(R_{1,m})]$ is bounded by $q(m)$ with
$\log q(m) / m^{d+1} \to 0$. -/
def HasBoundedConductorIndex (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂) : Prop :=
  ∃ q : ℕ → ℕ,
    (∀ m : ℕ, 1 ≤ q m) ∧
    Tendsto (fun m : ℕ ↦ Real.log (q m : ℝ) / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) ∧
    ∀ m : ℕ, ∃ cls : R₂.sections m → Fin (q m),
      ∀ s₁ s₂ : R₂.sections m, cls s₁ = cls s₂ →
        ∃ t ∈ R₁.sections m, φ.ringHom t = (s₁ : B) - (s₂ : B)

theorem hasBoundedConductorIndex_iff (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂) :
    HasBoundedConductorIndex d φ ↔
      ∃ q : ℕ → ℕ,
        (∀ m : ℕ, 1 ≤ q m) ∧
        Tendsto (fun m : ℕ ↦ Real.log (q m : ℝ) / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) ∧
        ∀ m : ℕ, ∃ cls : R₂.sections m → Fin (q m),
          ∀ s₁ s₂ : R₂.sections m, cls s₁ = cls s₂ →
            ∃ t ∈ R₁.sections m, φ.ringHom t = (s₁ : B) - (s₂ : B) := by
  rfl

private lemma tendsto_rank_div_pow_succ_zero {d : ℕ} {R : AdelicGradedSectionRing A}
    (hgeom : ennrealGeomVol d R ≠ ⊤) :
    Tendsto (fun m : ℕ ↦ (R.rank m : ℝ) / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) := by
  have hgp : 0 ≤ geomVol d R := by rw [geomVol_def]; exact ENNReal.toReal_nonneg
  have hlt : ennrealGeomVol d R < ENNReal.ofReal ((geomVol d R) + 1) := by
    rw [geomVol_def]
    have h1 : ENNReal.ofReal (ennrealGeomVol d R).toReal <
        ENNReal.ofReal ((ennrealGeomVol d R).toReal + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
    rwa [ENNReal.ofReal_toReal hgeom] at h1
  rw [ennrealGeomVol_def] at hlt
  have hev : ∀ᶠ m : ℕ in atTop,
      (R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) <
        ENNReal.ofReal (geomVol d R + 1) :=
    Filter.eventually_lt_of_limsup_lt hlt
  have hbound : ∀ᶠ m : ℕ in atTop,
      (R.rank m : ℝ) / ((m : ℝ) ^ (d + 1)) ≤ (geomVol d R + 1) / (m : ℝ) := by
    filter_upwards [hev, eventually_ge_atTop 1] with m hm_lt hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmd_pos : (0 : ℝ) < (m : ℝ) ^ d := pow_pos hm_pos d
    have hfac_ge : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hcast :
        (R.rank m : ℝ≥0∞) * (d.factorial : ℝ≥0∞) / ((m : ℝ≥0∞) ^ d) =
          ENNReal.ofReal ((R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d)) := by
      rw [ENNReal.ofReal_div_of_pos hmd_pos, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (le_of_lt hm_pos),
        ENNReal.ofReal_natCast]
    rw [hcast] at hm_lt
    have hreal : (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) < geomVol d R + 1 :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hm_lt
    have hrank_le : (R.rank m : ℝ) / ((m : ℝ) ^ d) ≤ geomVol d R + 1 := by
      have h1 : (R.rank m : ℝ) / ((m : ℝ) ^ d) ≤
          (R.rank m : ℝ) * (d.factorial : ℝ) / ((m : ℝ) ^ d) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hmd_pos)
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) hfac_ge
      exact le_trans h1 (le_of_lt hreal)
    calc
      (R.rank m : ℝ) / ((m : ℝ) ^ (d + 1))
          = ((R.rank m : ℝ) / ((m : ℝ) ^ d)) / (m : ℝ) := by rw [pow_succ, div_div]
      _ ≤ (geomVol d R + 1) / (m : ℝ) := div_le_div_of_nonneg_right hrank_le (le_of_lt hm_pos)
  refine squeeze_zero' ?_ hbound (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards with m
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

private lemma ennreal_limsup_add_le_bi (f g : ℕ → ℝ≥0∞) :
    Filter.limsup (fun m ↦ f m + g m) atTop ≤ Filter.limsup f atTop + Filter.limsup g atTop := by
  by_cases htop : Filter.limsup f atTop + Filter.limsup g atTop = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨hf_ne, hg_ne⟩ := ENNReal.add_ne_top.mp htop
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by simp)
    have hlt_f : Filter.limsup f atTop < Filter.limsup f atTop + (ε : ℝ≥0∞) / 2 :=
      ENNReal.lt_add_right hf_ne (ne_of_gt hε2)
    have hlt_g : Filter.limsup g atTop < Filter.limsup g atTop + (ε : ℝ≥0∞) / 2 :=
      ENNReal.lt_add_right hg_ne (ne_of_gt hε2)
    have hev : ∀ᶠ m in atTop,
        f m + g m ≤ Filter.limsup f atTop + Filter.limsup g atTop + (ε : ℝ≥0∞) := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_f,
        Filter.eventually_lt_of_limsup_lt hlt_g] with m hfm hgm
      calc
        f m + g m ≤ (Filter.limsup f atTop + (ε : ℝ≥0∞) / 2) +
            (Filter.limsup g atTop + (ε : ℝ≥0∞) / 2) := add_le_add (le_of_lt hfm) (le_of_lt hgm)
        _ = Filter.limsup f atTop + Filter.limsup g atTop +
            ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
        _ = Filter.limsup f atTop + Filter.limsup g atTop + (ε : ℝ≥0∞) := by
            rw [ENNReal.add_halves]
    exact Filter.limsup_le_of_le (by isBoundedDefault) hev

private lemma ennreal_limsup_tendsto_mul_le_bi {a b : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 L)) (hL : L ≠ ⊤) (hb : Filter.limsup b atTop ≠ ⊤) :
    Filter.limsup (fun m ↦ a m * b m) atTop ≤ L * Filter.limsup b atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hL_pos : (0 : ℝ≥0∞) < L + 1 := lt_of_le_of_lt zero_le (ENNReal.lt_add_right hL one_ne_zero)
  have hB_pos : (0 : ℝ≥0∞) < Filter.limsup b atTop + 1 :=
    lt_of_le_of_lt zero_le (ENNReal.lt_add_right hb one_ne_zero)
  set δ : ℝ≥0∞ :=
    min 1 (min (((ε : ℝ≥0∞) / 2) / (Filter.limsup b atTop + 1))
      (((ε : ℝ≥0∞) / 2) / (L + 1)))
  have hε2_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by simp)
  have hδ_pos : 0 < δ := by
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · exact ENNReal.div_pos (ne_of_gt hε2_pos)
        (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.one_ne_top⟩)
    · exact ENNReal.div_pos (ne_of_gt hε2_pos)
        (ENNReal.add_ne_top.mpr ⟨hL, ENNReal.one_ne_top⟩)
  have ha_ev : ∀ᶠ m in atTop, a m < L + δ :=
    (tendsto_order.mp ha).2 (L + δ) (ENNReal.lt_add_right hL (ne_of_gt hδ_pos))
  have hb_ev : ∀ᶠ m in atTop, b m < Filter.limsup b atTop + δ :=
    Filter.eventually_lt_of_limsup_lt (ENNReal.lt_add_right hb (ne_of_gt hδ_pos))
  have hprod_ev : ∀ᶠ m in atTop, a m * b m ≤ L * Filter.limsup b atTop + (ε : ℝ≥0∞) := by
    filter_upwards [ha_ev, hb_ev] with m ham hbm
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_B : δ * (Filter.limsup b atTop + 1) ≤ (ε : ℝ≥0∞) / 2 := by
      have h1 : δ ≤ ((ε : ℝ≥0∞) / 2) / (Filter.limsup b atTop + 1) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      calc
        δ * (Filter.limsup b atTop + 1)
            ≤ ((ε : ℝ≥0∞) / 2) / (Filter.limsup b atTop + 1) * (Filter.limsup b atTop + 1) := by
              gcongr
        _ = (ε : ℝ≥0∞) / 2 :=
              ENNReal.div_mul_cancel (ne_of_gt hB_pos)
                (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.one_ne_top⟩)
    have hδ_L : L * δ ≤ (ε : ℝ≥0∞) / 2 := by
      have h1 : δ ≤ ((ε : ℝ≥0∞) / 2) / (L + 1) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      calc
        L * δ ≤ (L + 1) * δ := by gcongr; exact le_self_add
        _ = δ * (L + 1) := mul_comm _ _
        _ ≤ ((ε : ℝ≥0∞) / 2) / (L + 1) * (L + 1) := by gcongr
        _ = (ε : ℝ≥0∞) / 2 :=
              ENNReal.div_mul_cancel (ne_of_gt hL_pos)
                (ENNReal.add_ne_top.mpr ⟨hL, ENNReal.one_ne_top⟩)
    calc
      a m * b m ≤ (L + δ) * (Filter.limsup b atTop + δ) :=
          mul_le_mul' (le_of_lt ham) (le_of_lt hbm)
      _ = L * Filter.limsup b atTop + L * δ + δ * (Filter.limsup b atTop + δ) := by ring
      _ ≤ L * Filter.limsup b atTop + L * δ + δ * (Filter.limsup b atTop + 1) := by
          gcongr
      _ ≤ L * Filter.limsup b atTop + (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := by
          gcongr
      _ = L * Filter.limsup b atTop + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
      _ = L * Filter.limsup b atTop + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
  exact Filter.limsup_le_of_le (by isBoundedDefault) hprod_ev

private lemma ennreal_limsup_shift_le (f : ℕ → ℝ≥0∞) (k₀ : ℕ) :
    Filter.limsup (fun m : ℕ ↦ f (m + k₀)) atTop ≤ Filter.limsup f atTop := by
  have hcomp : Tendsto (fun m : ℕ ↦ m + k₀) atTop atTop := tendsto_add_atTop_nat k₀
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hlt : Filter.limsup f atTop < Filter.limsup f atTop + (ε : ℝ≥0∞) :=
    ENNReal.lt_add_right htop.ne (ENNReal.coe_pos.mpr hε).ne'
  have hev : ∀ᶠ m : ℕ in atTop, f (m + k₀) ≤ Filter.limsup f atTop + (ε : ℝ≥0∞) :=
    (hcomp.eventually (Filter.eventually_lt_of_limsup_lt hlt)).mono fun _ h ↦ le_of_lt h
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev

/-- **Conductor-Multiplier Birational Invariance Theorem** (Moriwaki / Zariski): if a birational
pullback morphism $\varphi : R_1 \hookrightarrow R_2$ admits a non-zero-divisor conductor
multiplier $c \in R_{2, k_0}$ with $c \cdot R_{2, m} \subseteq \varphi(R_{1, m+k_0})$, and
$\mathrm{vol}_{\mathrm{geom}}(d, R_1) < \infty$, then
$\widehat{\mathrm{vol}}(d, R_2) = \widehat{\mathrm{vol}}(d, R_1)$. -/
theorem ennrealArakelovVol_eq_of_conductorMultiplier (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂)
    (hcond : HasConductorMultiplier φ) (hgeom : ennrealGeomVol d R₁ ≠ ⊤) :
    ennrealArakelovVol d R₂ = ennrealArakelovVol d R₁ := by
  apply le_antisymm _ (ennrealArakelovVol_le_of_birationalPullback d φ)
  by_cases htop : ennrealArakelovVol d R₁ = ⊤
  · rw [htop]; exact le_top
  obtain ⟨k₀, c, hc_mem, hc_reg, hmul⟩ := hcond
  set C₀ : ℝ := max 1 (R₂.supNorm k₀ c)
  have hC₀_ge : 1 ≤ C₀ := le_max_left _ _
  have hc_norm_le : R₂.supNorm k₀ c ≤ C₀ := le_max_right _ _
  have hstep : ∀ m : ℕ,
      R₂.smallSectionLogCount m ≤
        R₁.smallSectionLogCount (m + k₀) +
          (R₁.rank (m + k₀) : ℝ) * Real.log (Nat.ceil (2 * C₀) : ℝ) := by
    intro m
    classical
    have hex : ∀ s : B, s ∈ R₂.smallSections m →
        ∃ t : A, t ∈ R₁.scaledSmallSections (m + k₀) C₀ ∧ φ.ringHom t = c * s := by
      intro s hs
      rw [AdelicGradedSectionRing.mem_smallSections_iff] at hs
      obtain ⟨t, ht_mem, ht_eq⟩ := hmul m s hs.1
      refine ⟨t, ?_, ht_eq⟩
      rw [AdelicGradedSectionRing.mem_scaledSmallSections_iff]
      refine ⟨ht_mem, ?_⟩
      rw [← φ.norm_eq (m + k₀) t ht_mem, ht_eq]
      have hmul_mem : c * s = s * c := mul_comm c s
      rw [hmul_mem]
      calc
        R₂.supNorm (m + k₀) (s * c)
            ≤ R₂.supNorm m s * R₂.supNorm k₀ c := R₂.supNorm_mul_le hs.1 hc_mem
        _ ≤ 1 * C₀ := mul_le_mul hs.2 hc_norm_le (R₂.supNorm_nonneg k₀ c) zero_le_one
        _ = C₀ := one_mul C₀
    choose f hf_mem hf_eq using fun (s : R₂.smallSections m) ↦ hex s.1 s.2
    have hcard : (R₂.smallSections m).ncard ≤ (R₁.scaledSmallSections (m + k₀) C₀).ncard := by
      have hinj : Set.InjOn (fun s : B ↦ if hs : s ∈ R₂.smallSections m then f ⟨s, hs⟩ else 0)
          (R₂.smallSections m) := by
        intro s₁ hs₁ s₂ hs₂ heq
        simp only [hs₁, hs₂, ↓reduceDIte] at heq
        have h1 : c * s₁ = c * s₂ := by
          rw [← hf_eq ⟨s₁, hs₁⟩, ← hf_eq ⟨s₂, hs₂⟩, heq]
        exact hc_reg s₁ s₂ h1
      have hmaps : Set.MapsTo (fun s : B ↦ if hs : s ∈ R₂.smallSections m then f ⟨s, hs⟩ else 0)
          (R₂.smallSections m) (R₁.scaledSmallSections (m + k₀) C₀) := by
        intro s hs
        simp only [hs, ↓reduceDIte]
        exact hf_mem ⟨s, hs⟩
      exact Set.ncard_le_ncard_of_injOn _ hmaps hinj (R₁.finite_scaledSmallSections (m + k₀) C₀)
    have hpos2 : (0 : ℝ) < ((R₂.smallSections m).ncard : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (R₂.one_le_ncard_smallSections m)
    have hlog_le : R₂.smallSectionLogCount m ≤
        Real.log ((R₁.scaledSmallSections (m + k₀) C₀).ncard : ℝ) := by
      rw [AdelicGradedSectionRing.smallSectionLogCount_def]
      exact Real.log_le_log hpos2 (by exact_mod_cast hcard)
    exact le_trans hlog_le (R₁.log_ncard_scaledSmallSections_le (m + k₀) hC₀_ge)
  have hlogC_nonneg : 0 ≤ Real.log (Nat.ceil (2 * C₀) : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (Nat.ceil (2 * C₀) : ℝ) := by
      have h2 : (1 : ℝ) ≤ 2 * C₀ := by linarith
      exact le_trans h2 (Nat.le_ceil _)
    exact this
  let a : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (((m + k₀ : ℝ) / (m : ℝ)) ^ (d + 1))
  let b : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (R₁.smallSectionLogCount (m + k₀)) * ((d + 1).factorial : ℝ≥0∞) /
      (((m + k₀ : ℕ) : ℝ≥0∞) ^ (d + 1))
  let err : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal
      (((R₁.rank (m + k₀) : ℝ) * Real.log (Nat.ceil (2 * C₀) : ℝ)) *
        ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)))
  have hpt : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal (R₂.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
          ((m : ℝ≥0∞) ^ (d + 1)) ≤
        a m * b m + err m := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmk_pos : (0 : ℝ) < ((m + k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL :
        ENNReal.ofReal (R₂.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1)) =
          ENNReal.ofReal
            (R₂.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) := by
      rw [ENNReal.ofReal_div_of_pos (pow_pos hm_pos _),
        ENNReal.ofReal_mul (R₂.smallSectionLogCount_nonneg m), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (le_of_lt hm_pos), ENNReal.ofReal_natCast]
    have hab :
        a m * b m =
          ENNReal.ofReal
            (R₁.smallSectionLogCount (m + k₀) * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) := by
      have hb_eq :
          b m = ENNReal.ofReal
            (R₁.smallSectionLogCount (m + k₀) * ((d + 1).factorial : ℝ) /
              (((m + k₀ : ℕ) : ℝ) ^ (d + 1))) := by
        simp only [b]
        rw [ENNReal.ofReal_div_of_pos (pow_pos hmk_pos _),
          ENNReal.ofReal_mul (R₁.smallSectionLogCount_nonneg (m + k₀)), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (le_of_lt hmk_pos), ENNReal.ofReal_natCast]
      rw [hb_eq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [Nat.cast_add, div_pow]
      field_simp [ne_of_gt hm_pos, ne_of_gt (show (0 : ℝ) < (m : ℝ) + (k₀ : ℝ) by positivity)]
    have herr_nonneg :
        0 ≤ ((R₁.rank (m + k₀) : ℝ) * Real.log (Nat.ceil (2 * C₀) : ℝ)) *
          ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogC_nonneg) (Nat.cast_nonneg _))
        (by positivity)
    rw [hL, hab]
    simp only [err]
    rw [← ENNReal.ofReal_add
      (div_nonneg (mul_nonneg (R₁.smallSectionLogCount_nonneg _) (Nat.cast_nonneg _))
        (by positivity)) herr_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hstep m) (Nat.cast_nonneg (d + 1).factorial))
      (pow_nonneg (le_of_lt hm_pos) (d + 1))
    have hsplit :
        (R₁.smallSectionLogCount (m + k₀) +
            (R₁.rank (m + k₀) : ℝ) * Real.log (Nat.ceil (2 * C₀) : ℝ)) *
            ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) =
          R₁.smallSectionLogCount (m + k₀) * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) +
            ((R₁.rank (m + k₀) : ℝ) * Real.log (Nat.ceil (2 * C₀) : ℝ)) *
              ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) := by ring
    linarith
  have ha_tend : Tendsto a atTop (𝓝 1) := by
    have hratio : Tendsto (fun m : ℕ ↦ ((m + k₀ : ℝ) / (m : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (k₀ : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun m : ℕ ↦ 1 + (k₀ : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add h0
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne]
    have hpow : Tendsto (fun m : ℕ ↦ ((m + k₀ : ℝ) / (m : ℝ)) ^ (d + 1)) atTop (𝓝 1) := by
      simpa using hratio.pow (d + 1)
    simpa [a, Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hpow
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hrank_shift : Tendsto (fun m : ℕ ↦ (R₁.rank (m + k₀) : ℝ) / (((m + k₀ : ℕ) : ℝ) ^ (d + 1)))
        atTop (𝓝 0) :=
      (tendsto_rank_div_pow_succ_zero hgeom).comp (tendsto_add_atTop_nat k₀)
    have hratio_pow : Tendsto (fun m : ℕ ↦ (((m + k₀ : ℕ) : ℝ) / (m : ℝ)) ^ (d +
      1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m : ℕ ↦ (k₀ : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun m : ℕ ↦ 1 + (k₀ : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add h0
      have h2 : Tendsto (fun m : ℕ ↦ ((m + k₀ : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Nat.cast_add]
        field_simp [hm_ne]
      simpa using h2.pow (d + 1)
    have hprod : Tendsto (fun m : ℕ ↦
        ((R₁.rank (m + k₀) : ℝ) * Real.log (Nat.ceil (2 * C₀) : ℝ)) *
          ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦
          ((R₁.rank (m + k₀) : ℝ) / (((m + k₀ : ℕ) : ℝ) ^ (d + 1))) *
            ((((m + k₀ : ℕ) : ℝ) / (m : ℝ)) ^ (d + 1)) *
            (Real.log (Nat.ceil (2 * C₀) : ℝ) * ((d + 1).factorial : ℝ))) atTop (𝓝 0) := by
        simpa using ((hrank_shift.mul hratio_pow).mul_const
          (Real.log (Nat.ceil (2 * C₀) : ℝ) * ((d + 1).factorial : ℝ)))
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmk_ne : ((m + k₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_pow]
      field_simp [hm_ne, hmk_ne]
    simpa [err, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hprod
  have hb_le : Filter.limsup b atTop ≤ ennrealArakelovVol d R₁ := by
    rw [ennrealArakelovVol_def]
    exact ennreal_limsup_shift_le
      (fun m ↦ ENNReal.ofReal (R₁.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
        ((m : ℝ≥0∞) ^ (d + 1))) k₀
  have hb_ne_top : Filter.limsup b atTop ≠ ⊤ := ne_top_of_le_ne_top htop hb_le
  rw [ennrealArakelovVol_def]
  calc
    Filter.limsup
        (fun m : ℕ ↦ ENNReal.ofReal (R₂.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
          ((m : ℝ≥0∞) ^ (d + 1))) atTop
        ≤ Filter.limsup (fun m ↦ a m * b m + err m) atTop := Filter.limsup_le_limsup hpt
    _ ≤ Filter.limsup (fun m ↦ a m * b m) atTop + Filter.limsup err atTop :=
          ennreal_limsup_add_le_bi _ _
    _ ≤ 1 * Filter.limsup b atTop + 0 := by
          gcongr
          · exact ennreal_limsup_tendsto_mul_le_bi ha_tend ENNReal.one_ne_top hb_ne_top
          · exact le_of_eq herr_tend.limsup_eq
    _ = Filter.limsup b atTop := by simp
    _ ≤ ennrealArakelovVol d R₁ := hb_le

theorem arakelovVol_eq_of_conductorMultiplier (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂)
    (hcond : HasConductorMultiplier φ) (hgeom : ennrealGeomVol d R₁ ≠ ⊤) :
    arakelovVol d R₂ = arakelovVol d R₁ := by
  rw [arakelovVol_def, arakelovVol_def,
    ennrealArakelovVol_eq_of_conductorMultiplier d φ hcond hgeom]

/-- **Bounded-Conductor-Index Birational Invariance Theorem**: if the quotient index
$[R_{2,m} : \varphi(R_{1,m})]$ satisfies $\log [R_{2,m} : \varphi(R_{1,m})] = o(m^{d+1})$ and
$\mathrm{vol}_{\mathrm{geom}}(d, R_1) < \infty$, then
$\widehat{\mathrm{vol}}(d, R_2) = \widehat{\mathrm{vol}}(d, R_1)$. -/
theorem ennrealArakelovVol_eq_of_boundedConductorIndex (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂)
    (hidx : HasBoundedConductorIndex d φ) (hgeom : ennrealGeomVol d R₁ ≠ ⊤) :
    ennrealArakelovVol d R₂ = ennrealArakelovVol d R₁ := by
  apply le_antisymm _ (ennrealArakelovVol_le_of_birationalPullback d φ)
  obtain ⟨q, hq_pos, hq_tend, hcls⟩ := hidx
  have hstep : ∀ m : ℕ,
      R₂.smallSectionLogCount m ≤
        R₁.smallSectionLogCount m + Real.log (q m : ℝ) +
          (R₁.rank m : ℝ) * Real.log (Nat.ceil (2 * (2 : ℝ)) : ℝ) := by
    intro m
    classical
    obtain ⟨cls, hcls_diff⟩ := hcls m
    let S : Set (R₂.sections m) := {s | (s : B) ∈ R₂.smallSections m}
    have hS_fin : S.Finite := by
      exact (R₂.finite_smallSections m).preimage Subtype.val_injective.injOn
    have hS_ncard : S.ncard = (R₂.smallSections m).ncard := by
      have himg : Subtype.val '' S = R₂.smallSections m := by
        ext x
        constructor
        · rintro ⟨s, hs, rfl⟩; exact hs
        · intro hx
          have hx' := (AdelicGradedSectionRing.mem_smallSections_iff R₂ m x).mp hx
          exact ⟨⟨x, hx'.1⟩, hx, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    have hfiber : ∀ c : Fin (q m),
        (S ∩ cls ⁻¹' {c}).ncard ≤ (R₁.scaledSmallSections m 2).ncard := by
      intro c
      by_cases hne : (S ∩ cls ⁻¹' {c}).Nonempty
      · obtain ⟨s₀, hs₀⟩ := hne
        have hex : ∀ s : R₂.sections m, s ∈ S ∩ cls ⁻¹' {c} →
            ∃ t : A, t ∈ R₁.scaledSmallSections m 2 ∧ φ.ringHom t = (s : B) - (s₀ : B) := by
          intro s hs
          have hceq : cls s = cls s₀ := by
            rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hs hs₀
            rw [hs.2, hs₀.2]
          obtain ⟨t, ht_mem, ht_eq⟩ := hcls_diff s s₀ hceq
          refine ⟨t, ?_, ht_eq⟩
          rw [AdelicGradedSectionRing.mem_scaledSmallSections_iff]
          refine ⟨ht_mem, ?_⟩
          rw [← φ.norm_eq m t ht_mem, ht_eq, sub_eq_add_neg]
          have hneg : R₂.supNorm m (-(s₀ : B)) = R₂.supNorm m (s₀ : B) := by
            simpa using R₂.supNorm_zsmul m (-1 : ℤ) s₀.2
          have hs_le : R₂.supNorm m (s : B) ≤ 1 :=
            ((AdelicGradedSectionRing.mem_smallSections_iff R₂ m (s : B)).mp hs.1).2
          have hs₀_le : R₂.supNorm m (s₀ : B) ≤ 1 :=
            ((AdelicGradedSectionRing.mem_smallSections_iff R₂ m (s₀ : B)).mp hs₀.1).2
          calc
            R₂.supNorm m ((s : B) + -(s₀ : B))
                ≤ R₂.supNorm m (s : B) + R₂.supNorm m (-(s₀ : B)) :=
                  R₂.supNorm_add_le m s.2 (neg_mem s₀.2)
            _ = R₂.supNorm m (s : B) + R₂.supNorm m (s₀ : B) := by rw [hneg]
            _ ≤ 1 + 1 := add_le_add hs_le hs₀_le
            _ = 2 := by norm_num
        choose f hf_mem hf_eq using fun (x : ↑(S ∩ cls ⁻¹' {c})) ↦ hex x.1 x.2
        have hinj : Set.InjOn (fun x : R₂.sections m ↦
            if hx : x ∈ S ∩ cls ⁻¹' {c} then f ⟨x, hx⟩ else 0) (S ∩ cls ⁻¹' {c}) := by
          intro x₁ hx₁ x₂ hx₂ heq
          simp only [hx₁, hx₂, ↓reduceDIte] at heq
          have hsub : (x₁ : B) - (s₀ : B) = (x₂ : B) - (s₀ : B) := by
            rw [← hf_eq ⟨x₁, hx₁⟩, ← hf_eq ⟨x₂, hx₂⟩, heq]
          exact Subtype.ext (sub_left_inj.mp hsub)
        have hmaps : Set.MapsTo (fun x : R₂.sections m ↦
            if hx : x ∈ S ∩ cls ⁻¹' {c} then f ⟨x, hx⟩ else 0)
            (S ∩ cls ⁻¹' {c}) (R₁.scaledSmallSections m 2) := by
          intro x hx
          simp only [hx, ↓reduceDIte]
          exact hf_mem ⟨x, hx⟩
        exact Set.ncard_le_ncard_of_injOn _ hmaps hinj (R₁.finite_scaledSmallSections m 2)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
        exact Nat.zero_le _
    have hcard : (R₂.smallSections m).ncard ≤ q m * (R₁.scaledSmallSections m 2).ncard := by
      rw [← hS_ncard]
      have hfin_eq : S.ncard = (hS_fin.toFinset).card := (Set.ncard_eq_toFinset_card S hS_fin)
      rw [hfin_eq]
      have hbi : hS_fin.toFinset ⊆
          Finset.univ.biUnion (fun c : Fin (q m) ↦
            (hS_fin.inter_of_left (cls ⁻¹' {c})).toFinset) := by
        intro s hs
        rw [Set.Finite.mem_toFinset] at hs
        rw [Finset.mem_biUnion]
        refine ⟨cls s, Finset.mem_univ _, ?_⟩
        rw [Set.Finite.mem_toFinset]
        exact ⟨hs, rfl⟩
      calc
        hS_fin.toFinset.card
            ≤ (Finset.univ.biUnion (fun c : Fin (q m) ↦
                (hS_fin.inter_of_left (cls ⁻¹' {c})).toFinset)).card := Finset.card_le_card hbi
        _ ≤ ∑ c : Fin (q m), (hS_fin.inter_of_left (cls ⁻¹' {c})).toFinset.card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _c : Fin (q m), (R₁.scaledSmallSections m 2).ncard := by
              refine Finset.sum_le_sum fun c _ ↦ ?_
              rw [← Set.ncard_eq_toFinset_card _ (hS_fin.inter_of_left _)]
              exact hfiber c
        _ = q m * (R₁.scaledSmallSections m 2).ncard := by
              simp [Finset.sum_const, Finset.card_univ]
    have hpos2 : (0 : ℝ) < ((R₂.smallSections m).ncard : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (R₂.one_le_ncard_smallSections m)
    have hq_rpos : (0 : ℝ) < (q m : ℝ) := by exact_mod_cast hq_pos m
    have hscaled_pos : (0 : ℝ) < ((R₁.scaledSmallSections m 2).ncard : ℝ) := by
      have h0 : (0 : A) ∈ R₁.scaledSmallSections m 2 := by
        rw [AdelicGradedSectionRing.mem_scaledSmallSections_iff]
        exact ⟨zero_mem _, by rw [R₁.supNorm_zero]; norm_num⟩
      have h1 : 1 ≤ (R₁.scaledSmallSections m 2).ncard :=
        (Set.ncard_pos (R₁.finite_scaledSmallSections m 2)).mpr ⟨0, h0⟩
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
    have hlog1 : R₂.smallSectionLogCount m ≤
        Real.log (q m : ℝ) + Real.log ((R₁.scaledSmallSections m 2).ncard : ℝ) := by
      rw [AdelicGradedSectionRing.smallSectionLogCount_def,
        ← Real.log_mul (ne_of_gt hq_rpos) (ne_of_gt hscaled_pos)]
      exact Real.log_le_log hpos2 (by exact_mod_cast hcard)
    have hlog2 := R₁.log_ncard_scaledSmallSections_le m (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hlog4_nonneg : 0 ≤ Real.log (Nat.ceil (2 * (2 : ℝ)) : ℝ) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (Nat.ceil (2 * (2 : ℝ)) : ℝ) := le_trans (by norm_num) (Nat.le_ceil _)
    exact this
  let err : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal
      ((Real.log (q m : ℝ) + (R₁.rank m : ℝ) * Real.log (Nat.ceil (2 * (2 : ℝ)) : ℝ)) *
        ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)))
  have hpt : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal (R₂.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
          ((m : ℝ≥0∞) ^ (d + 1)) ≤
        ENNReal.ofReal (R₁.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1)) + err m := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_ge : (1 : ℝ) ≤ (q m : ℝ) := by exact_mod_cast hq_pos m
    have hlogq_nonneg : 0 ≤ Real.log (q m : ℝ) := Real.log_nonneg hq_ge
    have hL :
        ENNReal.ofReal (R₂.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1)) =
          ENNReal.ofReal
            (R₂.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) := by
      rw [ENNReal.ofReal_div_of_pos (pow_pos hm_pos _),
        ENNReal.ofReal_mul (R₂.smallSectionLogCount_nonneg m), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (le_of_lt hm_pos), ENNReal.ofReal_natCast]
    have hR :
        ENNReal.ofReal (R₁.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1)) =
          ENNReal.ofReal
            (R₁.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) := by
      rw [ENNReal.ofReal_div_of_pos (pow_pos hm_pos _),
        ENNReal.ofReal_mul (R₁.smallSectionLogCount_nonneg m), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (le_of_lt hm_pos), ENNReal.ofReal_natCast]
    have herr_nonneg :
        0 ≤ (Real.log (q m : ℝ) + (R₁.rank m : ℝ) * Real.log (Nat.ceil (2 * (2 : ℝ)) : ℝ)) *
          ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) :=
      div_nonneg (mul_nonneg (add_nonneg hlogq_nonneg (mul_nonneg (Nat.cast_nonneg _)
        hlog4_nonneg)) (Nat.cast_nonneg _)) (by positivity)
    rw [hL, hR]
    simp only [err]
    rw [← ENNReal.ofReal_add
      (div_nonneg (mul_nonneg (R₁.smallSectionLogCount_nonneg m) (Nat.cast_nonneg _))
        (by positivity)) herr_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hstep m) (Nat.cast_nonneg (d + 1).factorial))
      (pow_nonneg (le_of_lt hm_pos) (d + 1))
    have hsplit :
        (R₁.smallSectionLogCount m + Real.log (q m : ℝ) +
            (R₁.rank m : ℝ) * Real.log (Nat.ceil (2 * (2 : ℝ)) : ℝ)) *
            ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) =
          R₁.smallSectionLogCount m * ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) +
            (Real.log (q m : ℝ) + (R₁.rank m : ℝ) * Real.log (Nat.ceil (2 * (2 : ℝ)) : ℝ)) *
              ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1)) := by ring
    linarith
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hrank_tend := (tendsto_rank_div_pow_succ_zero hgeom).mul_const
      (Real.log (Nat.ceil (2 * (2 : ℝ)) : ℝ))
    have hsum : Tendsto (fun m : ℕ ↦
        (Real.log (q m : ℝ) + (R₁.rank m : ℝ) * Real.log (Nat.ceil (2 * (2 : ℝ)) : ℝ)) *
          ((d + 1).factorial : ℝ) / ((m : ℝ) ^ (d + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦
          (Real.log (q m : ℝ) / ((m : ℝ) ^ (d + 1)) +
            ((R₁.rank m : ℝ) / ((m : ℝ) ^ (d + 1))) * Real.log (Nat.ceil (2 * (2 : ℝ)) : ℝ)) *
            ((d + 1).factorial : ℝ)) atTop (𝓝 0) := by
        simpa using (hq_tend.add hrank_tend).mul_const ((d + 1).factorial : ℝ)
      refine h1.congr fun m ↦ ?_
      ring
    simpa [err, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hsum
  rw [ennrealArakelovVol_def, ennrealArakelovVol_def]
  calc
    Filter.limsup
        (fun m : ℕ ↦ ENNReal.ofReal (R₂.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
          ((m : ℝ≥0∞) ^ (d + 1))) atTop
        ≤ Filter.limsup
            (fun m : ℕ ↦
              ENNReal.ofReal (R₁.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
                ((m : ℝ≥0∞) ^ (d + 1)) + err m) atTop := Filter.limsup_le_limsup hpt
    _ ≤ Filter.limsup
          (fun m : ℕ ↦ ENNReal.ofReal (R₁.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1))) atTop + Filter.limsup err atTop :=
          ennreal_limsup_add_le_bi _ _
    _ = Filter.limsup
          (fun m : ℕ ↦ ENNReal.ofReal (R₁.smallSectionLogCount m) * ((d + 1).factorial : ℝ≥0∞) /
            ((m : ℝ≥0∞) ^ (d + 1))) atTop := by
          rw [herr_tend.limsup_eq, add_zero]

theorem arakelovVol_eq_of_boundedConductorIndex (d : ℕ) {R₁ : AdelicGradedSectionRing A}
    {R₂ : AdelicGradedSectionRing B} (φ : BirationalPullbackMorphism R₁ R₂)
    (hidx : HasBoundedConductorIndex d φ) (hgeom : ennrealGeomVol d R₁ ≠ ⊤) :
    arakelovVol d R₂ = arakelovVol d R₁ := by
  rw [arakelovVol_def, arakelovVol_def,
    ennrealArakelovVol_eq_of_boundedConductorIndex d φ hidx hgeom]

end BirationalInvariance


end PaperLib.AlgebraicGeometry.AdelicSectionVolume
