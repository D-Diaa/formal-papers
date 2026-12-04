module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.GonalityLocus
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjSym
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.VectorBundle.SegreInvariant

/-!
# Brill–Noether, Hilbert, and Vector-Bundle Moduli Numerics, Algebra, and Predicates

Under standard Lean axioms, numerical invariants, algebraic lifting and avoidance lemmas, and
canonical
scheme-theoretic and sheaf-theoretic predicates for Brill–Noether theory, Hilbert schemes of curves
in projective space, and higher-rank vector-bundle moduli on curves:

* **Brill–Noether, gonality, Hilbert, and space-curve numerics**: general gonality
  `AlgebraicGeometry.generalGonality`, minimal Brill–Noether degree
  `AlgebraicGeometry.brillNoetherMinDegree`, degree bounds and rank monotonicity for
  `AlgebraicGeometry.brillNoetherNumber`, rank-$3$ specializations, expected Hilbert-scheme
  dimension `AlgebraicGeometry.hilbertCurveExpectedDim`, expected normal-bundle degree
  `AlgebraicGeometry.normalBundleExpectedDeg`, and nodal union arithmetic genus
  `AlgebraicGeometry.nodalUnionGenus`.
* **Higher-rank vector-bundle moduli and generic Segre numerics**: moduli dimension
  `AlgebraicGeometry.stableBundleModuliDim`, modular Segre remainder
  `AlgebraicGeometry.segreModRemainder`, generic Lange–Segre invariant
  `AlgebraicGeometry.genericSegreValue` with positivity and boundary vanishing criteria, and
  Nagata's rank-$2$ genus-$2$ value `AlgebraicGeometry.nagataSegreValue`.
* **Algebraic tools**: valuation-ring (in particular DVR) hyperplane-lift injectivity
  `IsDiscreteValuationRing.injective_of_residue_comp_injective` and finite proper subspace
  avoidance over infinite fields `Submodule.exists_notMem_of_finite_proper`.
* **Canonical geometric predicates on Layer 1–3 carriers**: tangent and normal sheaves
  `AlgebraicGeometry.Scheme.tangentSheaf` and `AlgebraicGeometry.Scheme.Hom.normalSheaf`,
  non-degenerate projective embeddings
  `TauCeti.AlgebraicGeometry.IsNonDegenerateProjectiveEmbedding`, unobstructedness in projective
  space `TauCeti.AlgebraicGeometry.IsUnobstructedInProjectiveSpace`, the Gieseker–Petri property
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.IsGiesekerPetri` with (under standard Lean
  axioms)
  Brill–Noether
  and gonality consequences plus witnesses on $\mathbb{P}^1_k$ and the genus-$3$ hyperelliptic
  septic curve $y^2 = x^7 - 1$, and vector-bundle predicates
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsSimple`, `IsMaxSubbundle`, and
  `HasMaxGenericRank`.

## Main declarations

* `AlgebraicGeometry.generalGonality`, `AlgebraicGeometry.brillNoetherMinDegree`,
  `AlgebraicGeometry.hilbertCurveExpectedDim`, `AlgebraicGeometry.normalBundleExpectedDeg`,
  `AlgebraicGeometry.nodalUnionGenus`
* `AlgebraicGeometry.stableBundleModuliDim`, `AlgebraicGeometry.segreModRemainder`,
  `AlgebraicGeometry.genericSegreValue`, `AlgebraicGeometry.nagataSegreValue`
* `IsDiscreteValuationRing.injective_of_residue_comp_injective`,
  `Submodule.exists_notMem_of_finite_proper`
* `AlgebraicGeometry.Scheme.tangentSheaf`, `AlgebraicGeometry.Scheme.Hom.normalSheaf`,
  `TauCeti.AlgebraicGeometry.IsNonDegenerateProjectiveEmbedding`,
  `TauCeti.AlgebraicGeometry.IsUnobstructedInProjectiveSpace`,
  `TauCeti.AlgebraicGeometry.RegularProperCurveCat.IsGiesekerPetri`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsSimple`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.IsMaxSubbundle`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.HasMaxGenericRank`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.hasMaxGenericRank_id`,
  `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.not_hasMaxGenericRank_zero`
-/

@[expose] public section

/-! ### Section 1: Brill–Noether, Gonality, Hilbert, and Space-Curve Numerics -/

section BrillNoetherAndHilbertNumerics

namespace AlgebraicGeometry

/-- The **general gonality** $\lfloor (g + 3) / 2 \rfloor \in \mathbb{Z}$ of a general smooth
curve of genus $g$. -/
def generalGonality (g : ℤ) : ℤ := (g + 3) / 2
/-- Definitional unfolding of `generalGonality`. -/
theorem generalGonality_def (g : ℤ) : generalGonality g = (g + 3) / 2 := rfl

/-- For non-negative genus $g \ge 0$, the general gonality is at least $1$. -/
theorem one_le_generalGonality {g : ℤ} (hg : 0 ≤ g) : 1 ≤ generalGonality g := by
  rw [generalGonality_def]; omega
/-- General gonality in genus $0$ equals $1$. -/
@[simp, grind =] theorem generalGonality_zero : generalGonality 0 = 1 := by
  rw [generalGonality_def]; omega
/-- General gonality in genus $1$ equals $2$. -/
@[simp, grind =] theorem generalGonality_one : generalGonality 1 = 2 := by
  rw [generalGonality_def]; omega
/-- General gonality in genus $2$ equals $2$. -/
@[simp, grind =] theorem generalGonality_two : generalGonality 2 = 2 := by
  rw [generalGonality_def]; omega
/-- General gonality in genus $3$ equals $3$. -/
@[simp, grind =] theorem generalGonality_three : generalGonality 3 = 3 := by
  rw [generalGonality_def]; omega

/-- For pencils ($r = 1$), $\rho(g, 1, d) \ge 0$ if and only if $d \ge \lfloor (g + 3) / 2 \rfloor$.
-/
theorem nonneg_brillNoetherNumber_one_iff_generalGonality_le (g d : ℤ) :
    0 ≤ brillNoetherNumber g 1 d ↔ generalGonality g ≤ d := by
  rw [nonneg_brillNoetherNumber_one_iff, generalGonality_def]; omega

/-- The general gonality always satisfies $g + 2 \le 2 \cdot \mathrm{generalGonality}(g)$. -/
theorem two_mul_generalGonality_ge (g : ℤ) : g + 2 ≤ 2 * generalGonality g := by
  rw [generalGonality_def]; omega

/-- The **minimal Brill–Noether degree**
$\lceil (r g + r(r + 1)) / (r + 1) \rceil = \lfloor (r g + r(r + 1) + r) / (r + 1) \rfloor$
for projective rank $r$ and genus $g$. -/
def brillNoetherMinDegree (r g : ℤ) : ℤ := (r * g + r * (r + 1) + r) / (r + 1)
/-- Definitional unfolding of `brillNoetherMinDegree`. -/
theorem brillNoetherMinDegree_def (r g : ℤ) :
    brillNoetherMinDegree r g = (r * g + r * (r + 1) + r) / (r + 1) := rfl

/-- For projective rank $r \ge 0$, $\rho(g, r, d) \ge 0$ if and only if
$d \ge \mathrm{brillNoetherMinDegree}(r, g)$. -/
theorem nonneg_brillNoetherNumber_iff_minDegree_le {r : ℤ} (hr : 0 ≤ r) (g d : ℤ) :
    0 ≤ brillNoetherNumber g r d ↔ brillNoetherMinDegree r g ≤ d := by
  rw [brillNoetherNumber_def, brillNoetherMinDegree_def]
  set x : ℤ := r * g + r * (r + 1) + r
  have hdiv_eq := Int.mul_ediv_add_emod x (r + 1)
  have hmod_nonneg : 0 ≤ x % (r + 1) := Int.emod_nonneg x (by omega)
  have hmod_lt : x % (r + 1) < r + 1 := Int.emod_lt_of_pos x (by omega)
  constructor <;> intro h <;> nlinarith

/-- For pencils ($r = 1$), the minimal Brill–Noether degree coincides with `generalGonality`. -/
@[simp, grind =] theorem brillNoetherMinDegree_one_eq_generalGonality (g : ℤ) :
    brillNoetherMinDegree 1 g = generalGonality g := by
  rw [brillNoetherMinDegree_def, generalGonality_def]; ring_nf
/-- For space curves ($r = 3$), the minimal Brill–Noether degree equals
$\lfloor (3 g + 15) / 4 \rfloor$. -/
@[simp, grind =] theorem brillNoetherMinDegree_three (g : ℤ) :
    brillNoetherMinDegree 3 g = (3 * g + 15) / 4 := by
  rw [brillNoetherMinDegree_def]; ring_nf

/-- Whenever $g \ge 0$, $r \ge 1$, and $\rho(g, r, d) \ge 0$, we have $r \le d$. -/
theorem le_deg_of_brillNoetherNumber_nonneg {g r d : ℤ} (hg : 0 ≤ g) (hr : 1 ≤ r)
    (hbn : 0 ≤ brillNoetherNumber g r d) : r ≤ d := by
  rw [brillNoetherNumber_def] at hbn; nlinarith

/-- Whenever $g \ge 1$, $r \ge 1$, and $\rho(g, r, d) \ge 0$, we have $r + 1 \le d$. -/
theorem succ_le_deg_of_pos_genus_of_brillNoetherNumber_nonneg {g r d : ℤ} (hg : 1 ≤ g)
    (hr : 1 ≤ r) (hbn : 0 ≤ brillNoetherNumber g r d) : r + 1 ≤ d := by
  rw [brillNoetherNumber_def] at hbn; nlinarith

/-- Downward rank monotonicity of the Brill–Noether number in the special range: if
$0 \le r_1 \le r_2$ and $0 \le g - d + r_2$, then $\rho(g, r_2, d) \le \rho(g, r_1, d)$. -/
theorem brillNoetherNumber_mono_rank_of_nonneg {g r₁ r₂ d : ℤ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    (hspec : 0 ≤ g - d + r₂) : brillNoetherNumber g r₂ d ≤ brillNoetherNumber g r₁ d := by
  rw [brillNoetherNumber_def, brillNoetherNumber_def]
  have hdiff : g - (r₁ + 1) * (g - d + r₁) - (g - (r₂ + 1) * (g - d + r₂)) =
      (r₂ - r₁) * ((g - d + r₂) + (r₁ + 1)) := by ring
  have hnonneg : 0 ≤ (r₂ - r₁) * ((g - d + r₂) + (r₁ + 1)) :=
    mul_nonneg (by omega) (by omega)
  linarith

/-- For space curves ($r = 3$), the Brill–Noether number equals $\rho(g, 3, d) = 4d - 3g - 12$. -/
theorem brillNoetherNumber_three (g d : ℤ) :
    brillNoetherNumber g 3 d = 4 * d - 3 * g - 12 := by
  rw [brillNoetherNumber_def]; ring

/-- For space curves ($r = 3$), $\rho(g, 3, d) \ge 0$ if and only if $3g + 12 \le 4d$. -/
theorem nonneg_brillNoetherNumber_three_iff (g d : ℤ) :
    0 ≤ brillNoetherNumber g 3 d ↔ 3 * g + 12 ≤ 4 * d := by
  rw [brillNoetherNumber_three]; omega

/-- For space curves ($r = 3$), $\rho(g, 3, d) \ge 0$ if and only if
$\lfloor (3g + 15) / 4 \rfloor \le d$. -/
theorem nonneg_brillNoetherNumber_three_iff_minDegree (g d : ℤ) :
    0 ≤ brillNoetherNumber g 3 d ↔ (3 * g + 15) / 4 ≤ d := by
  rw [nonneg_brillNoetherNumber_iff_minDegree_le (by omega : (0 : ℤ) ≤ 3),
    brillNoetherMinDegree_three]

/-- The **expected Hilbert-scheme dimension**
$\chi(N_{C / \mathbb{P}^r}) = (r + 1) d - (r - 3)(g - 1)$ for a curve of genus $g$ and degree $d$
in $\mathbb{P}^r$. -/
def hilbertCurveExpectedDim (g r d : ℤ) : ℤ := (r + 1) * d - (r - 3) * (g - 1)
/-- Definitional unfolding of `hilbertCurveExpectedDim`. -/
theorem hilbertCurveExpectedDim_def (g r d : ℤ) :
    hilbertCurveExpectedDim g r d = (r + 1) * d - (r - 3) * (g - 1) := rfl
/-- In $\mathbb{P}^3$ ($r = 3$), the expected Hilbert-scheme dimension equals $4 d$. -/
@[simp, grind =] theorem hilbertCurveExpectedDim_three (g d : ℤ) :
    hilbertCurveExpectedDim g 3 d = 4 * d := by rw [hilbertCurveExpectedDim_def]; ring

/-- Decomposition of the expected Hilbert-scheme dimension into the Brill–Noether number,
$\dim \mathrm{PGL}_{r+1}$, and $\dim \mathcal{M}_g = 3g - 3$. -/
theorem hilbertCurveExpectedDim_eq_brillNoetherNumber_add (g r d : ℤ) :
    hilbertCurveExpectedDim g r d = brillNoetherNumber g r d + pglDim r + (3 * g - 3) := by
  rw [hilbertCurveExpectedDim_def, brillNoetherNumber_def, pglDim_def]; ring

/-- The **expected normal-bundle degree** $\deg(N_{C / \mathbb{P}^r}) = (r + 1)d + 2g - 2$ for a
smooth curve of genus $g$ and degree $d$ in $\mathbb{P}^r$. -/
def normalBundleExpectedDeg (g r d : ℤ) : ℤ := (r + 1) * d + 2 * g - 2
/-- Definitional unfolding of `normalBundleExpectedDeg`. -/
theorem normalBundleExpectedDeg_def (g r d : ℤ) :
    normalBundleExpectedDeg g r d = (r + 1) * d + 2 * g - 2 := rfl
/-- In $\mathbb{P}^3$ ($r = 3$), the expected normal-bundle degree equals $4 d + 2 g - 2$. -/
@[simp, grind =] theorem normalBundleExpectedDeg_three (g d : ℤ) :
    normalBundleExpectedDeg g 3 d = 4 * d + 2 * g - 2 := by rw [normalBundleExpectedDeg_def]; ring

/-- The **arithmetic genus of a nodal union** $g(C_1 \cup_\delta C_2) = g_1 + g_2 + \delta - 1$ of
two curves of genera $g_1, g_2$ meeting transversely at $\delta$ nodes. -/
def nodalUnionGenus (g₁ g₂ δ : ℤ) : ℤ := g₁ + g₂ + δ - 1
/-- Definitional unfolding of `nodalUnionGenus`. -/
theorem nodalUnionGenus_def (g₁ g₂ δ : ℤ) :
    nodalUnionGenus g₁ g₂ δ = g₁ + g₂ + δ - 1 := rfl

/-- In $\mathbb{P}^3$, the expected Hilbert-scheme dimension of a nodal union of degree $d_1 + d_2$
is additive and independent of the genera and node count:
$\chi(N_{(C_1 \cup_\delta C_2)/\mathbb{P}^3}) = 4(d_1 + d_2)$. -/
theorem hilbertCurveExpectedDim_three_add (g₁ g₂ δ d₁ d₂ : ℤ) :
    hilbertCurveExpectedDim (nodalUnionGenus g₁ g₂ δ) 3 (d₁ + d₂) = 4 * (d₁ + d₂) :=
  hilbertCurveExpectedDim_three (nodalUnionGenus g₁ g₂ δ) (d₁ + d₂)

end AlgebraicGeometry

end BrillNoetherAndHilbertNumerics

/-! ### Section 2: Higher-Rank Vector-Bundle Moduli and Generic Segre Numerics -/

section VectorBundleModuliAndSegreNumerics

namespace AlgebraicGeometry

/-- The **expected dimension of the moduli space of stable rank-$r$ vector bundles** on a smooth
projective curve of genus $g$: $\dim \mathcal{U}_C(r, d) = r^2(g - 1) + 1$ (valid for $g \ge 2$,
$r \ge 1$). -/
def stableBundleModuliDim (g r : ℕ) : ℕ := r ^ 2 * (g - 1) + 1
/-- Definitional unfolding of `stableBundleModuliDim`. -/
theorem stableBundleModuliDim_def (g r : ℕ) :
    stableBundleModuliDim g r = r ^ 2 * (g - 1) + 1 := rfl
/-- In rank $r = 1$ with $g \ge 1$, the bundle moduli dimension equals the Jacobian dimension $g$.
-/
theorem stableBundleModuliDim_rank_one {g : ℕ} (hg : 1 ≤ g) :
    stableBundleModuliDim g 1 = g := by rw [stableBundleModuliDim_def]; omega
/-- In rank $r = 2$, the bundle moduli dimension equals $4(g - 1) + 1$. -/
@[simp, grind =] theorem stableBundleModuliDim_rank_two (g : ℕ) :
    stableBundleModuliDim g 2 = 4 * (g - 1) + 1 := by rw [stableBundleModuliDim_def]; ring
/-- For $g \ge 2$ and $r \ge 1$, the bundle moduli dimension is at least $2$. -/
theorem two_le_stableBundleModuliDim {g r : ℕ} (hg : 2 ≤ g) (hr : 1 ≤ r) :
    2 ≤ stableBundleModuliDim g r := by
  rw [stableBundleModuliDim_def]
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hmul : 1 ≤ r ^ 2 * (g - 1) := Nat.mul_pos hr2 (by omega)
  omega
/-- The bundle moduli dimension `stableBundleModuliDim g r` is always positive. -/
theorem pos_stableBundleModuliDim (g r : ℕ) : 0 < stableBundleModuliDim g r := Nat.succ_pos _

/-- The **modular Segre remainder** $\varepsilon(g, r, d, t) \in \{0, \dots, r - 1\}$ (totalized to
$0$ at $r = 0$) satisfying
$t(r - t)(g - 1) + \varepsilon(g, r, d, t) \equiv t d \pmod{r}$. -/
def segreModRemainder (g r : ℕ) (d : ℤ) (t : ℕ) : ℤ :=
  if r = 0 then 0 else ((t : ℤ) * d - (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1)) % (r : ℤ)
/-- Definitional unfolding of `segreModRemainder`. -/
theorem segreModRemainder_def (g r : ℕ) (d : ℤ) (t : ℕ) :
    segreModRemainder g r d t =
      if r = 0 then 0 else ((t : ℤ) * d - (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1)) % (r : ℤ) := rfl
/-- At rank $r = 0$, the modular Segre remainder is totalized to $0$. -/
@[simp, grind =] theorem segreModRemainder_zero_rank (g : ℕ) (d : ℤ) (t : ℕ) :
    segreModRemainder g 0 d t = 0 := by rw [segreModRemainder_def]; simp
/-- The modular Segre remainder is always non-negative. -/
theorem segreModRemainder_nonneg (g r : ℕ) (d : ℤ) (t : ℕ) :
    0 ≤ segreModRemainder g r d t := by
  rw [segreModRemainder_def]
  split_ifs with hr
  · exact le_rfl
  · exact Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hr)
/-- For positive rank $r > 0$, the modular Segre remainder is strictly less than $r$. -/
theorem segreModRemainder_lt {g r : ℕ} (hr : 0 < r) (d : ℤ) (t : ℕ) :
    segreModRemainder g r d t < r := by
  rw [segreModRemainder_def, ite_eq_right_iff.mpr fun h ↦ (hr.ne' h).elim]
  exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hr)
/-- For positive rank $r > 0$, adding the modular Segre remainder to $t(r - t)(g - 1)$ recovers
$t d \pmod{r}$. -/
theorem segreModRemainder_modEq {g r : ℕ} (hr : 0 < r) (d : ℤ) (t : ℕ) :
    (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1) + segreModRemainder g r d t ≡
      (t : ℤ) * d [ZMOD (r : ℤ)] := by
  rw [segreModRemainder_def, ite_eq_right_iff.mpr fun h ↦ (hr.ne' h).elim, Int.modEq_iff_dvd]
  set A : ℤ := (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1)
  refine ⟨((t : ℤ) * d - A) / (r : ℤ), ?_⟩
  have hdiv := Int.mul_ediv_add_emod ((t : ℤ) * d - A) (r : ℤ)
  linarith
/-- Twisting the degree $d \mapsto d + r m$ leaves the modular Segre remainder unchanged. -/
theorem segreModRemainder_twist (g r : ℕ) (d m : ℤ) (t : ℕ) :
    segreModRemainder g r (d + (r : ℤ) * m) t = segreModRemainder g r d t := by
  rw [segreModRemainder_def, segreModRemainder_def]
  split_ifs with hr
  · rfl
  · have hEq : (t : ℤ) * (d + (r : ℤ) * m) - (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1) =
        ((t : ℤ) * d - (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1)) + (r : ℤ) * ((t : ℤ) * m) := by
      ring
    rw [hEq, Int.add_mul_emod_self_left]

/-- The **generic Lange–Segre value**
$s_t^{\mathrm{gen}}(g, r, d) := t(r - t)(g - 1) + \varepsilon(g, r, d, t) \in \mathbb{Z}$,
the minimal integer $\ge t(r - t)(g - 1)$ congruent to $t d \pmod{r}$ (for $r > 0$). -/
def genericSegreValue (g r : ℕ) (d : ℤ) (t : ℕ) : ℤ :=
  (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1) + segreModRemainder g r d t
/-- Definitional unfolding of `genericSegreValue`. -/
theorem genericSegreValue_def (g r : ℕ) (d : ℤ) (t : ℕ) :
    genericSegreValue g r d t =
      (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1) + segreModRemainder g r d t := rfl
/-- For positive rank $r > 0$, the generic Segre value satisfies
$s_t^{\mathrm{gen}}(g, r, d) \equiv t d \pmod{r}$. -/
theorem genericSegreValue_modEq {g r : ℕ} (hr : 0 < r) (d : ℤ) (t : ℕ) :
    genericSegreValue g r d t ≡ (t : ℤ) * d [ZMOD (r : ℤ)] :=
  segreModRemainder_modEq hr d t
/-- The generic Segre value is at least the Hirschowitz base term $t(r - t)(g - 1)$. -/
theorem genericSegreValue_ge (g r : ℕ) (d : ℤ) (t : ℕ) :
    (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1) ≤ genericSegreValue g r d t := by
  rw [genericSegreValue_def]; linarith [segreModRemainder_nonneg g r d t]
/-- For $g \ge 2$ and $1 \le t < r$, the generic Segre value is strictly positive. -/
theorem genericSegreValue_pos {g r : ℕ} (hg : 2 ≤ g) {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t < r)
    (d : ℤ) : 0 < genericSegreValue g r d t := by
  have hge := genericSegreValue_ge g r d t
  have hmul : 0 < (t : ℤ) * ((r : ℤ) - t) * ((g : ℤ) - 1) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  linarith
/-- Twisting the degree $d \mapsto d + r m$ leaves the generic Segre value unchanged. -/
theorem genericSegreValue_twist (g r : ℕ) (d m : ℤ) (t : ℕ) :
    genericSegreValue g r (d + (r : ℤ) * m) t = genericSegreValue g r d t := by
  rw [genericSegreValue_def, genericSegreValue_def, segreModRemainder_twist]
private lemma genericSegreValue_add_sub_eq (g r : ℕ) (d : ℤ) (t : ℕ) :
    genericSegreValue g r d t + (t : ℤ) - r =
      ((r : ℤ) - t) * ((t : ℤ) * ((g : ℤ) - 1) - 1) + segreModRemainder g r d t := by
  rw [genericSegreValue_def]; ring
/-- For $g \ge 3$ and $1 \le t < r$, the shifted generic Segre value
$s_t^{\mathrm{gen}}(g, r, d) + t - r$ is strictly positive. -/
theorem genericSegreValue_add_sub_pos_of_three_le_genus {g r : ℕ} (hg : 3 ≤ g) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t < r) (d : ℤ) :
    0 < genericSegreValue g r d t + (t : ℤ) - r := by
  rw [genericSegreValue_add_sub_eq]
  have hrem := segreModRemainder_nonneg g r d t
  have hpos : 0 < ((r : ℤ) - t) * ((t : ℤ) * ((g : ℤ) - 1) - 1) :=
    mul_pos (by omega) (by nlinarith)
  linarith
/-- For $g \ge 2$ and $1 \le t < r$, the shifted generic Segre value
$s_t^{\mathrm{gen}}(g, r, d) + t - r$ is non-negative. -/
theorem genericSegreValue_add_sub_nonneg_of_two_le_genus {g r : ℕ} (hg : 2 ≤ g) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t < r) (d : ℤ) :
    0 ≤ genericSegreValue g r d t + (t : ℤ) - r := by
  rw [genericSegreValue_add_sub_eq]
  have hrem := segreModRemainder_nonneg g r d t
  have hnonneg : 0 ≤ ((r : ℤ) - t) * ((t : ℤ) * ((g : ℤ) - 1) - 1) :=
    mul_nonneg (by omega) (by nlinarith)
  linarith
/-- For $g \ge 2$, $1 \le t < r$, and positive modular remainder $\varepsilon(g, r, d, t) > 0$,
the shifted generic Segre value $s_t^{\mathrm{gen}}(g, r, d) + t - r$ is strictly positive. -/
theorem genericSegreValue_add_sub_pos_of_remainder_pos {g r : ℕ} (hg : 2 ≤ g) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t < r) {d : ℤ} (hrem : 0 < segreModRemainder g r d t) :
    0 < genericSegreValue g r d t + (t : ℤ) - r := by
  rw [genericSegreValue_add_sub_eq]
  have hnonneg : 0 ≤ ((r : ℤ) - t) * ((t : ℤ) * ((g : ℤ) - 1) - 1) :=
    mul_nonneg (by omega) (by nlinarith)
  linarith
/-- Boundary vanishing characterization of the shifted generic Segre value: for $g \ge 2$ and
$1 \le t < r$, $s_t^{\mathrm{gen}}(g, r, d) + t - r = 0$ if and only if $g = 2$, $t = 1$, and
$\varepsilon(g, r, d, t) = 0$. -/
theorem genericSegreValue_add_sub_eq_zero_iff {g r : ℕ} (hg : 2 ≤ g) {t : ℕ} (ht₁ : 1 ≤ t)
    (ht₂ : t < r) (d : ℤ) :
    genericSegreValue g r d t + (t : ℤ) - r = 0 ↔
      g = 2 ∧ t = 1 ∧ segreModRemainder g r d t = 0 := by
  rw [genericSegreValue_add_sub_eq]
  have hrem := segreModRemainder_nonneg g r d t
  have hrt : (0 : ℤ) < (r : ℤ) - t := by omega
  have hprod_nonneg : 0 ≤ ((r : ℤ) - t) * ((t : ℤ) * ((g : ℤ) - 1) - 1) :=
    mul_nonneg hrt.le (by nlinarith)
  constructor
  · intro hz
    have hrem0 : segreModRemainder g r d t = 0 := by linarith
    have hprod0 : ((r : ℤ) - t) * ((t : ℤ) * ((g : ℤ) - 1) - 1) = 0 := by linarith
    have htg0 : (t : ℤ) * ((g : ℤ) - 1) - 1 = 0 := (mul_eq_zero.mp hprod0).resolve_left hrt.ne'
    exact ⟨by nlinarith, by nlinarith, hrem0⟩
  · rintro ⟨rfl, rfl, hrem0⟩; rw [hrem0]; ring

/-- **Nagata's rank-$2$ genus-$2$ generic Segre invariant**: $2$ for even degree $d$ and $1$ for
odd degree $d$. -/
def nagataSegreValue (d : ℤ) : ℤ := if d % 2 = 0 then 2 else 1
/-- Definitional unfolding of `nagataSegreValue`. -/
theorem nagataSegreValue_def (d : ℤ) :
    nagataSegreValue d = if d % 2 = 0 then 2 else 1 := rfl

/-- Nagata's Segre value is at least $1$. -/
theorem one_le_nagataSegreValue (d : ℤ) : 1 ≤ nagataSegreValue d := by
  rw [nagataSegreValue_def]; split_ifs <;> omega
/-- Nagata's Segre value is at most $2$. -/
theorem nagataSegreValue_le_two (d : ℤ) : nagataSegreValue d ≤ 2 := by
  rw [nagataSegreValue_def]; split_ifs <;> omega
/-- Nagata's Segre value has the same parity as the degree $d$:
$\mathrm{nagataSegreValue}(d) \equiv d \pmod{2}$. -/
theorem nagataSegreValue_modEq (d : ℤ) : nagataSegreValue d ≡ d [ZMOD 2] := by
  rw [nagataSegreValue_def, Int.ModEq]; split_ifs with h <;> omega
/-- Nagata's Segre value equals $1$ if and only if $d$ is odd. -/
@[simp, grind =] theorem nagataSegreValue_eq_one_iff (d : ℤ) :
    nagataSegreValue d = 1 ↔ d % 2 ≠ 0 := by
  rw [nagataSegreValue_def]; split_ifs with h <;> simp [h]
/-- Nagata's Segre value equals $2$ if and only if $d$ is even. -/
@[simp, grind =] theorem nagataSegreValue_eq_two_iff (d : ℤ) :
    nagataSegreValue d = 2 ↔ d % 2 = 0 := by
  rw [nagataSegreValue_def]; split_ifs with h <;> simp [h]
/-- Twisting the degree $d \mapsto d + 2 m$ leaves Nagata's Segre value unchanged. -/
theorem nagataSegreValue_twist (d m : ℤ) :
    nagataSegreValue (d + 2 * m) = nagataSegreValue d := by
  rw [nagataSegreValue_def, nagataSegreValue_def, Int.add_mul_emod_self_left d 2 m]
/-- At genus $g = 2$, rank $r = 2$, and subbundle rank $t = 1$, the generic Segre value equals
Nagata's value `nagataSegreValue d`. -/
theorem genericSegreValue_two_rank_two (d : ℤ) :
    genericSegreValue 2 2 d 1 = nagataSegreValue d := by
  rw [genericSegreValue_def, segreModRemainder_def, nagataSegreValue_def]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat, Nat.cast_one]
  split_ifs <;> omega

end AlgebraicGeometry

end VectorBundleModuliAndSegreNumerics

/-! ### Section 3: standard Lean axioms Algebraic Tools -/

section AlgebraicTools

namespace IsDiscreteValuationRing

private lemma exists_dvd_all_finset {R ι : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    (v : ι → R) {s : Finset ι} (hs : s.Nonempty) :
    ∃ j₀ ∈ s, ∀ j ∈ s, v j₀ ∣ v j := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, Finset.mem_singleton_self a, fun j hj ↦ by rw [Finset.mem_singleton.mp hj]⟩
  | cons a s ha hs ih =>
    obtain ⟨b, hbs, hb⟩ := ih
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond (v a) (v b)
    · refine ⟨a, Finset.mem_cons_self a s, fun j hj ↦ ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hjs
      · exact dvd_rfl
      · exact dvd_trans ⟨c, hc.symm⟩ (hb j hjs)
    · refine ⟨b, Finset.mem_cons_of_mem hbs, fun j hj ↦ ?_⟩
      rcases Finset.mem_cons.mp hj with rfl | hjs
      · exact ⟨c, hc.symm⟩
      · exact hb j hjs

/-- **Valuation-ring (and DVR) hyperplane-lift injectivity**: if an $R$-linear map
$\varphi : R^\iota \to_R R^{\iota'}$ over a valuation ring $R$ (in particular any discrete
valuation ring) with finite domain index type $\iota$ reduces over the residue field $\kappa(R)$
to an injective $\kappa(R)$-linear map $\psi : \kappa(R)^\iota \to_{\kappa(R)} \kappa(R)^{\iota'}$,
then $\varphi$ is injective. -/
theorem injective_of_residue_comp_injective {R ι ι' : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] [Finite ι] {φ : (ι → R) →ₗ[R] (ι' → R)}
    {ψ : (ι → IsLocalRing.ResidueField R) →ₗ[IsLocalRing.ResidueField R]
      (ι' → IsLocalRing.ResidueField R)}
    (hcompat : ∀ v i, IsLocalRing.residue R (φ v i) =
      ψ (fun j ↦ IsLocalRing.residue R (v j)) i)
    (hinj : Function.Injective ψ) : Function.Injective φ := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hvne
  have hex : ∃ j : ι, v j ≠ 0 := Function.ne_iff.mp hvne
  let _ : Fintype ι := Fintype.ofFinite ι
  have huniv : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨j, _⟩ := hex; exact ⟨j, Finset.mem_univ j⟩
  obtain ⟨j₀, _, hdiv⟩ := exists_dvd_all_finset v huniv
  have hv0 : v j₀ ≠ 0 := by
    obtain ⟨j, hj⟩ := hex; intro h0
    obtain ⟨c, hc⟩ := hdiv j (Finset.mem_univ j); exact hj (by rw [hc, h0, zero_mul])
  let w : ι → R := fun j ↦ if j = j₀ then 1 else Classical.choose (hdiv j (Finset.mem_univ j))
  have hvw : v = v j₀ • w := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, w]
    split_ifs with hj
    · rw [hj, mul_one]
    · exact Classical.choose_spec (hdiv j (Finset.mem_univ j))
  have hφw : φ w = 0 := by
    have hsmul : v j₀ • φ w = 0 := by rw [← map_smul, ← hvw, hv]
    funext i; exact (mul_eq_zero.mp (congr_fun hsmul i)).resolve_left hv0
  have hψw : ψ (fun j ↦ IsLocalRing.residue R (w j)) = 0 := by
    funext i; rw [← hcompat w i, hφw, Pi.zero_apply, map_zero, Pi.zero_apply]
  have hwres : (fun j ↦ IsLocalRing.residue R (w j)) = 0 := hinj (hψw.trans (map_zero ψ).symm)
  have hj₀ : IsLocalRing.residue R (w j₀) = 0 := congr_fun hwres j₀
  simp only [w, ite_true, map_one] at hj₀; exact one_ne_zero hj₀

end IsDiscreteValuationRing

namespace Submodule

/-- **Finite proper subspace avoidance over an infinite field**: a finite collection $S$ of proper
subspaces of a vector space $V$ over an infinite field $k$ does not cover $V$. -/
theorem exists_notMem_of_finite_proper {k V : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] {S : Set (Submodule k V)} (hfin : S.Finite)
    (hprop : ∀ W ∈ S, W ≠ ⊤) : ∃ v : V, ∀ W ∈ S, v ∉ W := by
  have _ : Finite S := hfin.to_subtype
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun W : S ↦ (W : Submodule k V)) (fun W ↦ hprop W.1 W.2)
  exact ⟨v, fun W hW ↦ hv ⟨W, hW⟩⟩

end Submodule

end AlgebraicTools

/-! ### Section 4: Canonical Geometric Predicates on Layer 1–3 Carriers -/

section GeometricPredicates

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u

namespace AlgebraicGeometry.Scheme

/-- The **tangent sheaf** $\mathcal{T}_{X/R} := \mathcal{H}\mathrm{om}_{\mathcal{O}_X}(\Omega_{X/R},
\mathcal{O}_X)$ of a scheme $X$ over $\mathrm{Spec}(R)$. -/
noncomputable def tangentSheaf (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] : X.Modules :=
  (ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules)
/-- Definitional unfolding of `Scheme.tangentSheaf`. -/
theorem tangentSheaf_def (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    X.tangentSheaf R = (ihom (X.relativeDifferentials R)).obj (𝟙_ X.Modules) := rfl

namespace Hom

/-- The **normal sheaf** $\mathcal{N}_{X/Y} := \mathcal{H}\mathrm{om}_{\mathcal{O}_X}(i^*
\mathcal{I}_{X/Y}, \mathcal{O}_X)$ of a scheme morphism $i : X \to Y$. -/
noncomputable def normalSheaf {X Y : Scheme.{u}} (i : X ⟶ Y) : X.Modules :=
  (ihom ((Scheme.Modules.pullback i).obj i.ker.sheaf)).obj (𝟙_ X.Modules)
/-- Definitional unfolding of `Scheme.Hom.normalSheaf`. -/
theorem normalSheaf_def {X Y : Scheme.{u}} (i : X ⟶ Y) :
    i.normalSheaf = (ihom ((Scheme.Modules.pullback i).obj i.ker.sheaf)).obj (𝟙_ X.Modules) := rfl

end Hom

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- A morphism $i : X \to \mathbb{P}^r_k$ is a **non-degenerate projective embedding of degree
$d$** if it is a closed immersion over $\mathrm{Spec}(k)$ whose pullback twisting sheaf
$i^* \mathcal{O}_{\mathbb{P}^r_k}(1)$ has Euler degree $d$ and whose global-section pullback map
$H^0(\mathbb{P}^r_k, \mathcal{O}(1)) \to H^0(X, i^*\mathcal{O}(1))$ is injective. -/
def IsNonDegenerateProjectiveEmbedding (k : Type u) [Field k] (r : ℕ) (d : ℤ)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (i : X ⟶ projectiveSpace k r) : Prop :=
  IsClosedImmersion i ∧ i.IsOver (Spec (.of k)) ∧
    ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne k r)).eulerDegree k = d ∧
    Function.Injective (i.pullbackSectionsLE (projectiveSpaceTwistingOne k r).obj ⊤ ⊤ le_rfl)
/-- Definitional equality for `IsNonDegenerateProjectiveEmbedding`. -/
theorem isNonDegenerateProjectiveEmbedding_def (k : Type u) [Field k] (r : ℕ) (d : ℤ)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (i : X ⟶ projectiveSpace k r) :
    IsNonDegenerateProjectiveEmbedding k r d i =
      (IsClosedImmersion i ∧ i.IsOver (Spec (.of k)) ∧
        ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne k r)).eulerDegree k = d ∧
        Function.Injective
          (i.pullbackSectionsLE (projectiveSpaceTwistingOne k r).obj ⊤ ⊤ le_rfl)) := rfl
/-- Characterization of `IsNonDegenerateProjectiveEmbedding` in terms of its four defining
properties. -/
@[grind =]
theorem isNonDegenerateProjectiveEmbedding_iff (k : Type u) [Field k] (r : ℕ) (d : ℤ)
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (i : X ⟶ projectiveSpace k r) :
    IsNonDegenerateProjectiveEmbedding k r d i ↔
      IsClosedImmersion i ∧ i.IsOver (Spec (.of k)) ∧
        ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne k r)).eulerDegree k = d ∧
        Function.Injective
          (i.pullbackSectionsLE (projectiveSpaceTwistingOne k r).obj ⊤ ⊤ le_rfl) := Iff.rfl

/-- A morphism $i : X \to \mathbb{P}^r_k$ is **unobstructed in projective space** if both
$H^1(X, \mathcal{N}_{X/\mathbb{P}^r_k}) = 0$ and
$H^1(X, i^* \mathcal{T}_{\mathbb{P}^r_k / k}) = 0$. -/
def IsUnobstructedInProjectiveSpace (k : Type u) [Field k] (r : ℕ)
    {X : Scheme.{u}} (i : X ⟶ projectiveSpace k r) : Prop :=
  Subsingleton (Scheme.Modules.Cohomology i.normalSheaf 1) ∧
    Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k)) 1)
/-- Definitional equality for `IsUnobstructedInProjectiveSpace`. -/
theorem isUnobstructedInProjectiveSpace_def (k : Type u) [Field k] (r : ℕ)
    {X : Scheme.{u}} (i : X ⟶ projectiveSpace k r) :
    IsUnobstructedInProjectiveSpace k r i =
      (Subsingleton (Scheme.Modules.Cohomology i.normalSheaf 1) ∧
        Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k)) 1)) := rfl
/-- Characterization of `IsUnobstructedInProjectiveSpace` via vanishing of $H^1$ of the normal
and pullback ambient tangent sheaves. -/
@[grind =]
theorem isUnobstructedInProjectiveSpace_iff (k : Type u) [Field k] (r : ℕ)
    {X : Scheme.{u}} (i : X ⟶ projectiveSpace k r) :
    IsUnobstructedInProjectiveSpace k r i ↔
      Subsingleton (Scheme.Modules.Cohomology i.normalSheaf 1) ∧
        Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback i).obj ((projectiveSpace k r).tangentSheaf k)) 1) := Iff.rfl

namespace RegularProperCurveCat

open scoped PaperLib.AlgebraicGeometry.Curves

/-- A regular proper curve $C$ over $k$ satisfies the **Gieseker–Petri condition** if for every
Riemann–Roch canonical divisor $K$ of $k(C)$ (of genus $g(C)$) and every divisor $D$ of $k(C)$,
the Petri multiplication map $\mu_0(D, K) : L(D) \otimes_k L(K - D) \to_k L(K)$ is injective. -/
def IsGiesekerPetri {k : Type u} [Field k] (C : RegularProperCurveCat k) : Prop :=
  ∀ (K : Divisor k C.toScheme.functionField),
    K.IsRiemannRochDivisor (C.toScheme.genus k) →
    ∀ (D : Divisor k C.toScheme.functionField), Function.Injective (Divisor.petriMap D K)
/-- Definitional equality for `RegularProperCurveCat.IsGiesekerPetri`. -/
theorem isGiesekerPetri_def {k : Type u} [Field k] (C : RegularProperCurveCat k) :
    C.IsGiesekerPetri =
      (∀ (K : Divisor k C.toScheme.functionField),
        K.IsRiemannRochDivisor (C.toScheme.genus k) →
        ∀ (D : Divisor k C.toScheme.functionField), Function.Injective (Divisor.petriMap D K)) :=
  rfl
/-- Characterization of `RegularProperCurveCat.IsGiesekerPetri` via injectivity of all Petri
multiplication maps. -/
@[grind =]
theorem isGiesekerPetri_iff {k : Type u} [Field k] (C : RegularProperCurveCat k) :
    C.IsGiesekerPetri ↔
      ∀ (K : Divisor k C.toScheme.functionField),
        K.IsRiemannRochDivisor (C.toScheme.genus k) →
        ∀ (D : Divisor k C.toScheme.functionField), Function.Injective (Divisor.petriMap D K) :=
  Iff.rfl

/-- **Brill–Noether non-negativity on Gieseker–Petri curves**: if $C$ is a Gieseker–Petri curve
over $k$ with exact constant field $k$ and $L \in W^r_d(C)$, then $\rho(g(C), r, d) \ge 0$. -/
theorem IsGiesekerPetri.brillNoetherNumber_nonneg_of_inBrillNoetherLocus {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hGP : C.IsGiesekerPetri)
    (hk : IsIntegrallyClosedIn k C.toScheme.functionField) {r : ℕ} {d : ℤ}
    {L : InvertibleSheaf C.toScheme} (hL : L.InBrillNoetherLocus k r d) :
    0 ≤ brillNoetherNumber (C.toScheme.genus k) r d := by
  rw [InvertibleSheaf.inBrillNoetherLocus_iff] at hL
  obtain ⟨D₀, ⟨eD⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf
    (PaperLib.AlgebraicGeometry.Curves.coheight_le_one C) L
  have hdeg : Divisor.degree
      (PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor C D₀) = d := by
    rw [PaperLib.AlgebraicGeometry.Curves.degree_equivFunctionFieldDivisor C,
      ← InvertibleSheaf.eulerDegree_eq_relativeDegree k
        (PaperLib.AlgebraicGeometry.Curves.coheight_le_one C) eD, hL.1]
  have hdim_eq : Module.finrank k (Scheme.Modules.Cohomology L.obj 0) =
      Divisor.dim (PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor C D₀) := by
    rw [Scheme.Modules.finrank_cohomology_congr k eD 0,
      SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim
        (PaperLib.AlgebraicGeometry.Curves.valuativeCriterion_existence C)
        (PaperLib.AlgebraicGeometry.Curves.coheight_le_one C),
      ← PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor_def C]
  set D : Divisor k C.toScheme.functionField :=
    PaperLib.AlgebraicGeometry.Curves.equivFunctionFieldDivisor C D₀
  have hr_le : r + 1 ≤ Divisor.dim D := hdim_eq ▸ hL.2
  let r' : ℕ := Divisor.dim D - 1
  have hr'_eq : Divisor.dim D = r' + 1 := by omega
  obtain ⟨K, hK⟩ := TauCeti.exists_isRiemannRochDivisor
    (PaperLib.AlgebraicGeometry.Curves.isFunctionField C) hk
  have hg_eq : C.toScheme.genus k = TauCeti.genus k C.toScheme.functionField :=
    PaperLib.AlgebraicGeometry.Curves.genus_toScheme_eq_genus_functionField C hk
  have hK' : K.IsRiemannRochDivisor (C.toScheme.genus k) := hg_eq.symm ▸ hK
  have hbn_r' : 0 ≤ brillNoetherNumber (C.toScheme.genus k) r' d := by
    rw [hg_eq, ← hdeg]
    exact Divisor.brillNoetherNumber_nonneg_of_injective_petriMap
      (PaperLib.AlgebraicGeometry.Curves.isFunctionField C) hk hK hr'_eq (hGP K hK' D)
  have hrr := Divisor.isRiemannRochDivisor_iff.mp hK' D
  rw [hr'_eq, hdeg] at hrr
  exact hbn_r'.trans (brillNoetherNumber_mono_rank_of_nonneg (Nat.cast_nonneg r)
    (Nat.cast_le.mpr (by omega)) (by omega))

/-- **Gonality lower bound on Gieseker–Petri curves**: every Gieseker–Petri curve $C$ over $k$
with exact constant field $k$ satisfies $\mathrm{generalGonality}(g(C)) \le \gamma_k(C)$. -/
theorem IsGiesekerPetri.generalGonality_le_gonality {k : Type u} [Field k]
    {C : RegularProperCurveCat k} (hGP : C.IsGiesekerPetri)
    (hk : IsIntegrallyClosedIn k C.toScheme.functionField) :
    generalGonality (C.toScheme.genus k) ≤ (C.gonality : ℤ) := by
  obtain ⟨hne, hgon⟩ := C.gonality_eq_sInf_inBrillNoetherLocus hk
  obtain ⟨L, hL⟩ := hgon ▸ Nat.sInf_mem hne
  exact (nonneg_brillNoetherNumber_one_iff_generalGonality_le _ _).mp
    (hGP.brillNoetherNumber_nonneg_of_inBrillNoetherLocus hk hL)

private lemma subsingleton_tensorProduct_of_eq_bot_left {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] {M N : Submodule k V} (hM : M = ⊥) :
    Subsingleton (TensorProduct k M N) := by
  have hzero : ∀ x : TensorProduct k M N, x = 0 := fun x ↦
    TensorProduct.inductionOn x
      (fun m n ↦ by
        have hm : m = 0 := Subtype.ext ((Submodule.mem_bot k).mp (hM ▸ m.2))
        rw [hm, TensorProduct.zero_tmul])
      (fun _ _ hx hy ↦ by rw [hx, hy, add_zero])
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

private lemma subsingleton_tensorProduct_of_eq_bot_right {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] {M N : Submodule k V} (hN : N = ⊥) :
    Subsingleton (TensorProduct k M N) := by
  have hzero : ∀ x : TensorProduct k M N, x = 0 := fun x ↦
    TensorProduct.inductionOn x
      (fun m n ↦ by
        have hn : n = 0 := Subtype.ext ((Submodule.mem_bot k).mp (hN ▸ n.2))
        rw [hn, TensorProduct.tmul_zero])
      (fun _ _ hx hy ↦ by rw [hx, hy, add_zero])
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- **standard Lean axioms Gieseker–Petri witness**: over any field $k$, the projective line
$\mathbb{P}^1_k$
is Gieseker–Petri (in fact $\deg(K) = -2$, so every divisor $D$ has either $\deg(D) < 0$ or
$\deg(K - D) < 0$ and the domain of the Petri map vanishes). -/
theorem projectiveLineCurve_isGiesekerPetri (k : Type u) [Field k] :
    (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k).IsGiesekerPetri := by
  intro K hK D
  have hk :=
    PaperLib.AlgebraicGeometry.Curves.isIntegrallyClosedIn_projectiveLineCurve (k := k)
  have hdegK : Divisor.degree K = -2 := by
    have hd := hK.degree_eq
      (PaperLib.AlgebraicGeometry.Curves.isFunctionField
        (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k)) hk
    rw [PaperLib.AlgebraicGeometry.Curves.genus_projectiveLineCurve] at hd; omega
  have hsum : Divisor.degree D + Divisor.degree (K - D) = -2 := by
    rw [← Divisor.degree_add, add_sub_cancel, hdegK]
  have _ : Subsingleton (TensorProduct k (riemannRochSpace D) (riemannRochSpace (K - D))) := by
    rcases lt_or_ge (Divisor.degree D) 0 with hD | hD
    · exact subsingleton_tensorProduct_of_eq_bot_left
        (TauCeti.riemannRochSpace_eq_bot_of_degree_neg
          (PaperLib.AlgebraicGeometry.Curves.isFunctionField
            (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k)) hD)
    · exact subsingleton_tensorProduct_of_eq_bot_right
        (TauCeti.riemannRochSpace_eq_bot_of_degree_neg
          (PaperLib.AlgebraicGeometry.Curves.isFunctionField
            (PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k)) (by omega))
  exact Function.injective_of_subsingleton _

private lemma hyperellipticSeptic_exact_and_genus {k : Type u} [Field k]
    [(hyperellipticSepticCurve k).IsCurveOver k]
    [∀ y : CodimensionOnePoint (hyperellipticSepticCurve k),
      IsDiscreteValuationRing ((hyperellipticSepticCurve k).presheaf.stalk y.1)]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    IsIntegrallyClosedIn k
        (RegularProperCurveCat.of (k := k) (hyperellipticSepticCurve k)).toScheme.functionField ∧
      (RegularProperCurveCat.of (k := k) (hyperellipticSepticCurve k)).toScheme.genus k = 3 ∧
      (hyperellipticSepticPencilSheaf k).InBrillNoetherLocus k 1 2 := by
  have hodd : Odd (Polynomial.X ^ 7 - Polynomial.C 1 : Polynomial k).natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C]; decide
  have hkC : IsIntegrallyClosedIn k
      (RegularProperCurveCat.of (k := k) (hyperellipticSepticCurve k)).toScheme.functionField :=
    twoChartModel.isIntegrallyClosedIn_functionField (transcendental_hyperellipticSepticCoordX k)
      (isIntegrallyClosedIn_of_sq_eq_of_odd hodd
        (IntermediateField.adjoin_root_eq_top (septicCurvePoly k))
        (by
          have hroot := root_X_pow_sub_C_pow 2
            (algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ 7 - Polynomial.C 1))
          rw [← septicCurvePoly_def] at hroot
          simpa only [AdjoinRoot.algebraMap_eq] using hroot))
  obtain ⟨_, hdeg, hh0, hh1, _, _⟩ :=
    isCliffordContributing_hyperellipticSepticPencilSheaf k h2 h7
  have hgC :
      (RegularProperCurveCat.of (k := k) (hyperellipticSepticCurve k)).toScheme.genus k = 3 := by
    have hrr := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hkC
      (hyperellipticSepticPencilSheaf k)
    rw [hdeg, hh0, hh1] at hrr; omega
  exact ⟨hkC, hgC,
    (InvertibleSheaf.inBrillNoetherLocus_iff k).mpr
      ⟨hdeg, by rw [← InvertibleSheaf.h0_def, hh0]⟩⟩

/-- **standard Lean axioms Gieseker–Petri counterexample**: away from characteristics $2$ and
$7$, the
genus-$3$ hyperelliptic septic curve $y^2 = x^7 - 1$ carries a $g^1_2$ with
$\rho(3, 1, 2) = -1 < 0$, so it is not Gieseker–Petri. -/
theorem not_isGiesekerPetri_hyperellipticSeptic {k : Type u} [Field k]
    [(hyperellipticSepticCurve k).IsCurveOver k]
    [∀ y : CodimensionOnePoint (hyperellipticSepticCurve k),
      IsDiscreteValuationRing ((hyperellipticSepticCurve k).presheaf.stalk y.1)]
    (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    ¬ (RegularProperCurveCat.of (k := k) (hyperellipticSepticCurve k)).IsGiesekerPetri := by
  intro hGP
  obtain ⟨hkC, hgC, hL⟩ := hyperellipticSeptic_exact_and_genus h2 h7
  have hbn := hGP.brillNoetherNumber_nonneg_of_inBrillNoetherLocus hkC hL
  rw [hgC, Nat.cast_ofNat, Nat.cast_one, brillNoetherNumber_one] at hbn; omega

/-- Away from characteristics $2$ and $7$, there exists a genus-$3$ regular proper curve over $k$
that fails the Gieseker–Petri condition. -/
theorem exists_not_isGiesekerPetri {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) (h7 : (7 : k) ≠ 0) :
    ∃ C : RegularProperCurveCat k, C.toScheme.genus k = 3 ∧ ¬ C.IsGiesekerPetri := by
  have _ : (hyperellipticSepticCurve k).IsCurveOver k :=
    twoChartModel.isCurveOver (hF := isFunctionField_hyperellipticSeptic k)
      (hx := hyperellipticSepticCoordX_ne_zero k) (transcendental_hyperellipticSepticCoordX k)
  obtain ⟨_, hgC, _⟩ := hyperellipticSeptic_exact_and_genus h2 h7
  exact ⟨RegularProperCurveCat.of (k := k) (hyperellipticSepticCurve k), hgC,
    not_isGiesekerPetri_hyperellipticSeptic h2 h7⟩

end RegularProperCurveCat

namespace FiniteLocallyFreeSheaf.FixedRank

/-- A constant-rank finite locally free sheaf $E$ on a scheme $X$ over $\mathrm{Spec}(k)$ is
**simple** if $\dim_k H^0(X, E^\vee \otimes E) = 1$. -/
def IsSimple (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {r : ℕ}
    (E : FixedRank X r) : Prop :=
  Module.finrank k (Scheme.Modules.Cohomology ((FiniteLocallyFreeSheaf.dual E.obj).obj ⊗ E.obj.obj)
    0) = 1
/-- Definitional equality for `FixedRank.IsSimple`. -/
theorem isSimple_def (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {r : ℕ}
    (E : FixedRank X r) :
    E.IsSimple k =
      (Module.finrank k
        (Scheme.Modules.Cohomology ((FiniteLocallyFreeSheaf.dual E.obj).obj ⊗ E.obj.obj) 0) = 1) :=
  rfl
/-- Characterization of `FixedRank.IsSimple` via $\dim_k H^0(X, E^\vee \otimes E) = 1$. -/
@[grind =]
theorem isSimple_iff (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {r : ℕ}
    (E : FixedRank X r) :
    E.IsSimple k ↔
      Module.finrank k
        (Scheme.Modules.Cohomology ((FiniteLocallyFreeSheaf.dual E.obj).obj ⊗ E.obj.obj) 0) = 1 :=
  Iff.rfl

/-- A morphism $i : F \to E$ from a rank-$s$ locally free sheaf $F$ to a rank-$r$ locally free
sheaf $E$ is a **maximal rank-$s$ subbundle** if $i$ is a monomorphism attaining
$\deg_k(F) = \delta_s(E)$. -/
def IsMaxSubbundle (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {r s : ℕ}
    (E : FixedRank X r) (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) : Prop :=
  Mono i ∧ vectorBundleDegree k F = maxFullSubbundleDegree k E s
/-- Definitional equality for `FixedRank.IsMaxSubbundle`. -/
theorem isMaxSubbundle_def (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {r s : ℕ} (E : FixedRank X r) (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) :
    E.IsMaxSubbundle k F i =
      (Mono i ∧ vectorBundleDegree k F = maxFullSubbundleDegree k E s) := rfl
/-- Characterization of `FixedRank.IsMaxSubbundle` via monomorphism and maximal degree. -/
@[grind =]
theorem isMaxSubbundle_iff (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {r s : ℕ} (E : FixedRank X r) (F : FixedRank X s) (i : F.obj.obj ⟶ E.obj.obj) :
    E.IsMaxSubbundle k F i ↔
      Mono i ∧ vectorBundleDegree k F = maxFullSubbundleDegree k E s := Iff.rfl

/-- A maximal rank-$s$ subbundle $F \hookrightarrow E$ computes the $s$-th Lange–Segre invariant:
$s_s(E) = s \cdot \deg_k(E) - r \cdot \deg_k(F)$. -/
theorem IsMaxSubbundle.segreInvariant_eq {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] {r s : ℕ} {E : FixedRank X r} {F : FixedRank X s}
    {i : F.obj.obj ⟶ E.obj.obj} (h : E.IsMaxSubbundle k F i) :
    segreInvariant k E s = (s : ℤ) * vectorBundleDegree k E - (r : ℤ) * vectorBundleDegree k F := by
  rw [FixedRank.segreInvariant_eq, h.2]

/-- A morphism $\varphi : E_1 \to E_2$ between constant-rank locally free sheaves on an integral
scheme $X$ has **maximal generic rank** if $\varphi$ is a monomorphism when $r_1 \le r_2$ and has
vanishing generic stalk cokernel when $r_2 \le r_1$. -/
def HasMaxGenericRank {X : Scheme.{u}} [IsIntegral X] {r₁ r₂ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} (φ : E₁.obj.obj ⟶ E₂.obj.obj) : Prop :=
  (r₁ ≤ r₂ → Mono φ) ∧ (r₂ ≤ r₁ → Subsingleton ((cokernel φ).presheaf.stalk (genericPoint X)))
/-- Definitional equality for `FixedRank.HasMaxGenericRank`. -/
theorem hasMaxGenericRank_def {X : Scheme.{u}} [IsIntegral X] {r₁ r₂ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} (φ : E₁.obj.obj ⟶ E₂.obj.obj) :
    HasMaxGenericRank (E₁ := E₁) (E₂ := E₂) φ =
      ((r₁ ≤ r₂ → Mono φ) ∧
        (r₂ ≤ r₁ → Subsingleton ((cokernel φ).presheaf.stalk (genericPoint X)))) := rfl
/-- Characterization of `FixedRank.HasMaxGenericRank` via generic injectivity and generic
surjectivity. -/
@[grind =]
theorem hasMaxGenericRank_iff {X : Scheme.{u}} [IsIntegral X] {r₁ r₂ : ℕ}
    {E₁ : FixedRank X r₁} {E₂ : FixedRank X r₂} (φ : E₁.obj.obj ⟶ E₂.obj.obj) :
    HasMaxGenericRank (E₁ := E₁) (E₂ := E₂) φ ↔
      (r₁ ≤ r₂ → Mono φ) ∧
        (r₂ ≤ r₁ → Subsingleton ((cokernel φ).presheaf.stalk (genericPoint X))) := Iff.rfl

/-- **Under standard Lean axioms, positive witness for `HasMaxGenericRank`**: on any integral
scheme $X$, the identity
morphism on any constant-rank finite locally free sheaf $E$ has maximal generic rank. -/
theorem hasMaxGenericRank_id {X : Scheme.{u}} [IsIntegral X] {r : ℕ} (E : FixedRank X r) :
    HasMaxGenericRank (E₁ := E) (E₂ := E) (𝟙 E.obj.obj) := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have hzero : IsZero (cokernel (𝟙 E.obj.obj)) := Limits.isZero_cokernel_of_epi (𝟙 E.obj.obj)
  have hstalk : IsZero ((cokernel (𝟙 E.obj.obj)).presheaf.stalk (genericPoint X)) :=
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat (genericPoint X)).map_isZero
      ((Scheme.Modules.toPresheaf X).map_isZero hzero)
  exact AddCommGrpCat.isZero_iff_subsingleton.mp hstalk

/-- **Under standard Lean axioms, negative witness for `HasMaxGenericRank`**: on any integral
scheme $X$, the zero
morphism $0 : E_1 \to E_2$ between constant-rank locally free sheaves with $0 < r_1 \le r_2$ fails
`HasMaxGenericRank`. -/
theorem not_hasMaxGenericRank_zero {X : Scheme.{u}} [IsIntegral X] {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (E₁ : FixedRank X r₁) (E₂ : FixedRank X r₂) :
    ¬ HasMaxGenericRank (E₁ := E₁) (E₂ := E₂) (0 : E₁.obj.obj ⟶ E₂.obj.obj) := by
  intro hmax
  have : Mono (0 : E₁.obj.obj ⟶ E₂.obj.obj) := hmax.1 hle
  have hid : 𝟙 E₁.obj.obj = 0 :=
    (cancel_mono (0 : E₁.obj.obj ⟶ E₂.obj.obj)).mp (by simp)
  have hzero : IsZero E₁.obj.obj := by
    rw [IsZero.iff_id_eq_zero]
    exact hid
  have hF0 : IsZero (FiniteLocallyFreeSheaf.free X PEmpty.{u + 1}).obj := by
    have h1 : IsZero (_root_.SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}) := by
      rw [IsZero.iff_id_eq_zero]
      exact Limits.Sigma.hom_ext _ _ fun i ↦ i.elim
    exact h1.of_iso (eqToIso (FiniteLocallyFreeSheaf.free_obj X PEmpty.{u + 1}))
  have hrank : E₁.obj.rank (genericPoint X) = 0 := by
    rw [congrArg (fun f ↦ f (genericPoint X))
      (FiniteLocallyFreeSheaf.rank_eq_of_iso (hzero.iso hF0)),
      FiniteLocallyFreeSheaf.rank_free_apply]
    simp
  have hrank_r1 : E₁.obj.rank (genericPoint X) = r₁ := E₁.rank_apply (genericPoint X)
  omega

end FiniteLocallyFreeSheaf.FixedRank

end TauCeti.AlgebraicGeometry

end GeometricPredicates
