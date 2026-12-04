module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.FieldTheory.Galois.FiberProduct
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Moret-Bailly Conic Parameterization and Potential-Automorphy Galois Bridging

Algebraic, $v$-adic, and Galois-theoretic foundations connecting rational points on smooth conics
and ternary quadrics (Moret-Bailly 1989) to the two-prime residual congruence bridge for potential
automorphy (Taylor 2002, and Harris, Shepherd-Barron, and Taylor 2010, Sections 3--4).

## Main declarations

- `SmoothConicPoint`, `ternaryConicForm`, `stereographicConicPoint`, `stereographicConicSlope`,
  `exists_smoothConicPoint_in_ball`, `infinite_smoothConicPoints_in_ball`,
  `exists_infinite_conicPoints_linearDisjoint`, `not_smoothConicPoint_two_three_rat`.
- `residualAvoidanceField`, `compositumExtension`, `compositumGalRestrictEquiv`, `restrictGalRep`,
  `ambientGalRestrictHom_surjective`, `simultaneous_linearDisjoint_matrix_preservation`,
  `isSolvable_gal_sup`, `solvable_linearDisjoint_tower_closure`.
- `subrepresentationEquivOrderIso`, `endomorphismAlgEquivOfEquiv`, `HasCoprimeImageOrder`,
  `HasSolvableImage`, `taylor_hsbt_two_prime_congruence_bridge`.
- `s3Mod7GLHom`, `s3Mod7Rep_isIrreducible`,
  `s3Mod7ProductDisjoint_preserves_image_and_irreducibility`,
  `not_isIrreducible_s3Mod7Rep_restrict_rotations`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.PotentialAutomorphy

open IntermediateField Polynomial

/-! ### Smooth Conics, Ternary Quadrics, and Stereographic Parameterization -/

section SmoothConicAlgebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- An $E$-rational point $(x, y)$ on the smooth affine conic $a x^2 + b y^2 = 1$ over $F$. -/
def SmoothConicPoint (a b : F) (x y : E) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ algebraMap F E a * x ^ 2 + algebraMap F E b * y ^ 2 = 1

/-- Homogeneous ternary quadric $a X^2 + b Y^2 - Z^2$ defining the projective conic closure. -/
def ternaryConicForm (a b : F) (X Y Z : E) : E :=
  algebraMap F E a * X ^ 2 + algebraMap F E b * Y ^ 2 - Z ^ 2

@[simp]
theorem ternaryConicForm_zero (a b : F) : ternaryConicForm a b (0 : E) 0 0 = 0 := by
  simp [ternaryConicForm]

/-- Negating the first coordinate preserves `SmoothConicPoint`. -/
theorem SmoothConicPoint.neg_left {a b : F} {x y : E} (h : SmoothConicPoint a b x y) :
    SmoothConicPoint a b (-x) y :=
  ⟨h.1, h.2.1, by simpa only [even_two.neg_pow] using h.2.2⟩

/-- Swapping coefficients and coordinates preserves `SmoothConicPoint`. -/
theorem SmoothConicPoint.swap {a b : F} {x y : E} (h : SmoothConicPoint a b x y) :
    SmoothConicPoint b a y x :=
  ⟨h.2.1, h.1, (add_comm _ _).trans h.2.2⟩

/-- Jacobian smoothness of $a x^2 + b y^2 = 1$ when $2 \neq 0$ in $E$. -/
theorem SmoothConicPoint.gradient_ne_zero {a b : F} {x y : E} (hchar : (2 : E) ≠ 0)
    (h : SmoothConicPoint a b x y) :
    2 * algebraMap F E a * x ≠ 0 ∨ 2 * algebraMap F E b * y ≠ 0 := by
  rcases h with ⟨ha, hb, hxy⟩
  by_contra hboth
  push Not at hboth
  rw [(mul_eq_zero.mp hboth.1).resolve_left
      (mul_ne_zero hchar ((map_ne_zero (algebraMap F E)).mpr ha)),
    (mul_eq_zero.mp hboth.2).resolve_left
      (mul_ne_zero hchar ((map_ne_zero (algebraMap F E)).mpr hb))] at hxy
  norm_num at hxy

/-- Affine chart correspondence $Z \neq 0$ between `ternaryConicForm` zeros and smooth points. -/
theorem smoothConicPoint_div_iff_ternaryConicForm_eq_zero {a b : F} {X Y Z : E} (hZ : Z ≠ 0) :
    SmoothConicPoint a b (X / Z) (Y / Z) ↔ a ≠ 0 ∧ b ≠ 0 ∧ ternaryConicForm a b X Y Z = 0 := by
  rw [SmoothConicPoint, ternaryConicForm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ sub_eq_zero.mpr ?_, fun h ↦ ?_⟩
  · have hmul := congrArg (· * Z ^ 2) h
    have hexp : (algebraMap F E a * (X / Z) ^ 2 + algebraMap F E b * (Y / Z) ^ 2) * Z ^ 2 =
        algebraMap F E a * X ^ 2 + algebraMap F E b * Y ^ 2 := by field_simp [hZ, pow_ne_zero 2 hZ]
    rwa [hexp, one_mul] at hmul
  · field_simp [hZ, pow_ne_zero 2 hZ]
    exact sub_eq_zero.mp h

/-- Rational stereographic parameterization of $a x^2 + b y^2 = 1$ centered at $(x_0, y_0)$. -/
noncomputable def stereographicConicPoint (a b : F) (x₀ y₀ t : E) : E × E :=
  (((1 - algebraMap F E a * algebraMap F E b * t ^ 2) * x₀ - 2 * algebraMap F E b * y₀ * t) /
      (1 + algebraMap F E a * algebraMap F E b * t ^ 2),
    ((1 - algebraMap F E a * algebraMap F E b * t ^ 2) * y₀ + 2 * algebraMap F E a * x₀ * t) /
      (1 + algebraMap F E a * algebraMap F E b * t ^ 2))

@[simp]
theorem stereographicConicPoint_zero (a b : F) (x₀ y₀ : E) :
    stereographicConicPoint a b x₀ y₀ 0 = (x₀, y₀) :=
  Prod.ext (by simp [stereographicConicPoint]) (by simp [stereographicConicPoint])

/-- Explicit rational slope functional inverting `stereographicConicPoint`. -/
noncomputable def stereographicConicSlope (a b : F) (x₀ y₀ : E) (p : E × E) : E :=
  (x₀ * p.2 - y₀ * p.1) / (1 + algebraMap F E a * x₀ * p.1 + algebraMap F E b * y₀ * p.2)

@[simp]
theorem stereographicConicSlope_self (a b : F) (x₀ y₀ : E) :
    stereographicConicSlope a b x₀ y₀ (x₀, y₀) = 0 := by
  simp [stereographicConicSlope, mul_comm]

/-- **Stereographic Rational Parameterization**: for $1 + a b t^2 \neq 0$,
`stereographicConicPoint` lies on $a x^2 + b y^2 = 1$. -/
theorem smoothConicPoint_stereographicConicPoint {a b : F} {x₀ y₀ : E}
    (hbase : SmoothConicPoint a b x₀ y₀) {t : E}
    (ht : 1 + algebraMap F E a * algebraMap F E b * t ^ 2 ≠ 0) :
    SmoothConicPoint a b (stereographicConicPoint a b x₀ y₀ t).1
      (stereographicConicPoint a b x₀ y₀ t).2 := by
  rcases hbase with ⟨ha, hb, hxy⟩
  refine ⟨ha, hb, ?_⟩
  simp only [stereographicConicPoint]
  field_simp [ht, pow_ne_zero 2 ht]
  trans (algebraMap F E a * x₀ ^ 2 + algebraMap F E b * y₀ ^ 2) *
      (1 + algebraMap F E a * algebraMap F E b * t ^ 2) ^ 2
  · ring
  · rw [hxy, one_mul]

/-- Left-inverse identity for `stereographicConicSlope` when $2 \neq 0$. -/
theorem stereographicConicSlope_stereographicConicPoint {a b : F} {x₀ y₀ : E}
    (hbase : SmoothConicPoint a b x₀ y₀) (hchar : (2 : E) ≠ 0) {t : E}
    (ht : 1 + algebraMap F E a * algebraMap F E b * t ^ 2 ≠ 0) :
    stereographicConicSlope a b x₀ y₀ (stereographicConicPoint a b x₀ y₀ t) = t := by
  rcases hbase with ⟨_, _, hxy⟩
  simp only [stereographicConicSlope, stereographicConicPoint]
  set A := algebraMap F E a
  set B := algebraMap F E b
  set D := 1 + A * B * t ^ 2
  have hnum : x₀ * (((1 - A * B * t ^ 2) * y₀ + 2 * A * x₀ * t) / D) -
      y₀ * (((1 - A * B * t ^ 2) * x₀ - 2 * B * y₀ * t) / D) =
      2 * t * (A * x₀ ^ 2 + B * y₀ ^ 2) / D := by
    field_simp [ht]
    ring
  have hden : 1 + A * x₀ * (((1 - A * B * t ^ 2) * x₀ - 2 * B * y₀ * t) / D) +
      B * y₀ * (((1 - A * B * t ^ 2) * y₀ + 2 * A * x₀ * t) / D) =
      (D + (1 - A * B * t ^ 2) * (A * x₀ ^ 2 + B * y₀ ^ 2)) / D := by
    field_simp [ht]
    ring
  have hD2 : D + (1 - A * B * t ^ 2) = 2 := by
    dsimp only [D]
    ring
  rw [hnum, hden, hxy, mul_one, mul_one, hD2]
  field_simp [ht, hchar]

/-- `stereographicConicPoint` is injective on `{t : E | 1 + a b t^2 ≠ 0}` when $2 \neq 0$. -/
theorem injOn_stereographicConicPoint {a b : F} {x₀ y₀ : E}
    (hbase : SmoothConicPoint a b x₀ y₀) (hchar : (2 : E) ≠ 0) :
    Set.InjOn (stereographicConicPoint a b x₀ y₀)
      {t : E | 1 + algebraMap F E a * algebraMap F E b * t ^ 2 ≠ 0} := fun _ ht₁ _ ht₂ heq ↦ by
  have h₁ := stereographicConicSlope_stereographicConicPoint hbase hchar ht₁
  rw [heq] at h₁
  exact h₁.symm.trans (stereographicConicSlope_stereographicConicPoint hbase hchar ht₂)

end SmoothConicAlgebra

/-- Pushing a smooth conic point forward along an $F$-algebra homomorphism. -/
theorem SmoothConicPoint.map {F E E' : Type*} [Field F] [Field E] [Algebra F E] [Field E']
    [Algebra F E'] (φ : E →ₐ[F] E') {a b : F} {x y : E} (h : SmoothConicPoint a b x y) :
    SmoothConicPoint a b (φ x) (φ y) :=
  ⟨h.1, h.2.1, by
    simpa only [map_add, map_mul, map_pow, map_one, AlgHom.commutes] using congrArg φ h.2.2⟩

/-! ### $v$-adic Approximation and Infinite Local Ball Density on Smooth Conics -/

section SmoothConicTopology

variable {F E : Type*} [Field F] [NormedField E] [Algebra F E]

private lemma rat_step_lt {u v t D : E} {C ε : ℝ} (hε : 0 < ε) (hD : 1 / 2 < ‖D‖)
    (ht1 : ‖t‖ ≤ 1) (huv : ‖u‖ + ‖v‖ ≤ C) (htC : 2 * C * ‖t‖ < ε) :
    ‖(u * t + v) * t / D‖ < ε := by
  have hD0 : 0 < ‖D‖ := by linarith
  rw [norm_div, norm_mul, div_lt_iff₀ hD0]
  have hut : ‖u‖ * ‖t‖ ≤ ‖u‖ := mul_le_of_le_one_right (norm_nonneg u) ht1
  have hutv : ‖u * t + v‖ ≤ C := by
    have htri := norm_add_le (u * t) v
    rw [norm_mul] at htri
    linarith
  have hprod := mul_le_mul_of_nonneg_right hutv (norm_nonneg t)
  have hεD := mul_lt_mul_of_pos_left hD hε
  linarith

/-- **$v$-adic Local Approximation**: every $\varepsilon$-ball around $(x_0, y_0)$ contains all
stereographic points with $\|t\| < \delta$. -/
theorem exists_smoothConicPoint_in_ball {a b : F} {x₀ y₀ : E}
    (hbase : SmoothConicPoint a b x₀ y₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ t : E, ‖t‖ < δ →
      1 + algebraMap F E a * algebraMap F E b * t ^ 2 ≠ 0 ∧
      SmoothConicPoint a b (stereographicConicPoint a b x₀ y₀ t).1
        (stereographicConicPoint a b x₀ y₀ t).2 ∧
      stereographicConicPoint a b x₀ y₀ t ∈ Metric.ball (x₀, y₀) ε := by
  set A := algebraMap F E a
  set B := algebraMap F E b
  let M : ℝ := ‖A * B‖ + 1
  let u₁ : E := -(2 * A * B * x₀)
  let v₁ : E := -(2 * B * y₀)
  let u₂ : E := -(2 * A * B * y₀)
  let v₂ : E := 2 * A * x₀
  let C : ℝ := ‖u₁‖ + ‖v₁‖ + ‖u₂‖ + ‖v₂‖ + 1
  have h2M : 0 < 2 * M := by positivity
  have h2C : 0 < 2 * C := by positivity
  refine ⟨min 1 (min (1 / (2 * M)) (ε / (2 * C))),
    lt_min zero_lt_one (lt_min (by positivity) (by positivity)), fun t ht ↦ ?_⟩
  have ht1 : ‖t‖ ≤ 1 := le_of_lt (ht.trans_le (min_le_left _ _))
  have htM : 2 * M * ‖t‖ < 1 :=
    (lt_div_iff₀' h2M).mp (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have htC : 2 * C * ‖t‖ < ε :=
    (lt_div_iff₀' h2C).mp (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have ht2 : ‖t ^ 2‖ ≤ ‖t‖ := by
    rw [norm_pow, sq]
    exact mul_le_of_le_one_right (norm_nonneg t) ht1
  have hABt : ‖A * B * t ^ 2‖ < 1 / 2 := by
    rw [norm_mul]
    have hle : ‖A * B‖ * ‖t ^ 2‖ ≤ M * ‖t‖ :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) ht2 (norm_nonneg _) (by positivity)
    linarith
  set D := 1 + A * B * t ^ 2
  have hD_half : 1 / 2 < ‖D‖ := by
    have htri := norm_one (α := E) ▸ (show (1 : E) = D - A * B * t ^ 2 by ring) ▸
      norm_sub_le D (A * B * t ^ 2)
    linarith
  have hD_ne : D ≠ 0 := norm_pos_iff.mp (by linarith)
  have hD_ne' : 1 + algebraMap F E a * algebraMap F E b * t ^ 2 ≠ 0 := hD_ne
  refine ⟨hD_ne, smoothConicPoint_stereographicConicPoint hbase hD_ne, ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  have hsub1 : (stereographicConicPoint a b x₀ y₀ t).1 - x₀ = (u₁ * t + v₁) * t / D := by
    simp only [stereographicConicPoint, u₁, v₁, D, A, B]
    field_simp [hD_ne']
    ring
  have hsub2 : (stereographicConicPoint a b x₀ y₀ t).2 - y₀ = (u₂ * t + v₂) * t / D := by
    simp only [stereographicConicPoint, u₂, v₂, D, A, B]
    field_simp [hD_ne']
    ring
  rw [hsub1, hsub2]
  exact ⟨rat_step_lt hε hD_half ht1 (by linarith [norm_nonneg u₂, norm_nonneg v₂]) htC,
    rat_step_lt hε hD_half ht1 (by linarith [norm_nonneg u₁, norm_nonneg v₁]) htC⟩

end SmoothConicTopology

section SmoothConicInfiniteBall

variable {F E : Type*} [Field F] [NontriviallyNormedField E] [Algebra F E]

private theorem infinite_ball_zero_of_pos {δ : ℝ} (hδ : 0 < δ) : {t : E | ‖t‖ < δ}.Infinite := by
  obtain ⟨c, hc0, hcδ⟩ := NormedField.exists_norm_lt E hδ
  obtain ⟨q, hq0, hq1⟩ := NormedField.exists_norm_lt_one E
  have hinj : Function.Injective (fun n : ℕ ↦ c * q ^ n) := fun m n hmn ↦ by
    have hnorm_eq : ‖q‖ ^ m = ‖q‖ ^ n := by
      simpa only [norm_pow] using congrArg norm (mul_left_cancel₀ (norm_pos_iff.mp hc0) hmn)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hnorm_eq (ne_of_gt (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hlt))
    · exact absurd hnorm_eq (ne_of_lt (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hgt))
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  change ‖c * q ^ n‖ < δ
  rw [norm_mul, norm_pow]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)) (le_of_lt hc0))
    (by rwa [mul_one])

/-- **Infinite Local Ball Density**: over a nontrivially normed field $E$ with $2 \neq 0$, every
open ball around $(x_0, y_0)$ contains infinitely many smooth $E$-points. -/
theorem infinite_smoothConicPoints_in_ball {a b : F} {x₀ y₀ : E}
    (hbase : SmoothConicPoint a b x₀ y₀) (hchar : (2 : E) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    {p : E × E | SmoothConicPoint a b p.1 p.2 ∧ p ∈ Metric.ball (x₀, y₀) ε}.Infinite := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_smoothConicPoint_in_ball hbase hε
  refine (((infinite_ball_zero_of_pos hδpos).image
    ((injOn_stereographicConicPoint hbase hchar).mono fun t ht ↦ (hδ t ht).1)).mono ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(hδ t ht).2.1, (hδ t ht).2.2⟩

end SmoothConicInfiniteBall

/-! ### Quadratic Conic Splitting and Galois Avoidance via Linear Disjointness -/

section QuadraticAvoidance

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- Adjoining $\alpha^2 = a \neq 0$ produces $(\alpha^{-1}, 0)$ on $a x^2 + b y^2 = 1$. -/
theorem smoothConicPoint_adjoin_sqrt_inv {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) {α : Ω}
    (hα : α ^ 2 = algebraMap F Ω a) :
    SmoothConicPoint a b ((AdjoinSimple.gen F α)⁻¹ : F⟮α⟯) (0 : F⟮α⟯) := by
  refine ⟨ha, hb, Subtype.ext ?_⟩
  have hgen : ((AdjoinSimple.gen F α : F⟮α⟯) : Ω) = α := rfl
  push_cast [hgen]
  rw [inv_pow, hα, mul_inv_cancel₀ ((map_ne_zero (algebraMap F Ω)).mpr ha)]
  ring

/-- Adjoining $\alpha^2 = (1 - b y_0^2)/a$ produces $(\alpha, y_0)$ on $a x^2 + b y^2 = 1$. -/
theorem smoothConicPoint_adjoin_fibre_sqrt {a b y₀ : F} (ha : a ≠ 0) (hb : b ≠ 0) {α : Ω}
    (hα : α ^ 2 = algebraMap F Ω ((1 - b * y₀ ^ 2) / a)) :
    SmoothConicPoint a b (AdjoinSimple.gen F α) (algebraMap F F⟮α⟯ y₀) := by
  refine ⟨ha, hb, Subtype.ext ?_⟩
  have hf : a * ((1 - b * y₀ ^ 2) / a) + b * y₀ ^ 2 = 1 := by
    field_simp [ha]
    ring
  have hgen : ((AdjoinSimple.gen F α : F⟮α⟯) : Ω) = α := rfl
  push_cast [hgen]
  rw [hα, ← map_pow, ← map_mul, ← map_mul, ← map_add, hf, map_one]

/-- Any $\alpha \in \Omega$ with $\alpha^2 = d \in F$ generates an extension of degree $\le 2$. -/
theorem finrank_adjoin_sq_le_two {d : F} {α : Ω} (hα : α ^ 2 = algebraMap F Ω d) :
    FiniteDimensional F F⟮α⟯ ∧ Module.finrank F F⟮α⟯ ≤ 2 := by
  let P : F[X] := X ^ 2 - C d
  have hP_monic : P.Monic := monic_X_pow_sub_C d (by decide : 2 ≠ 0)
  have hP_aeval : aeval α P = 0 := by simp [P, hα]
  have hint : IsIntegral F α := ⟨P, hP_monic, hP_aeval⟩
  refine ⟨adjoin.finiteDimensional hint, ?_⟩
  rw [adjoin.finrank hint]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hP_aeval) hP_monic.ne_zero).trans
    (natDegree_X_pow_sub_C (n := 2) (a := d)).le

/-- **Odd-Degree Galois Avoidance**: if $\alpha^2 = d \in F$ and $[K : F]$ is odd, then
$F(\alpha)$ is linearly disjoint from $K$ over $F$. -/
theorem linearDisjoint_adjoin_sq_of_odd_finrank {d : F} {α : Ω}
    (hα : α ^ 2 = algebraMap F Ω d) (K : IntermediateField F Ω) (hOdd : Odd (Module.finrank F K)) :
    F⟮α⟯.LinearDisjoint K := by
  obtain ⟨hfin, hle⟩ := finrank_adjoin_sq_le_two hα
  have _ : FiniteDimensional F F⟮α⟯ := hfin
  have hpos : 0 < Module.finrank F F⟮α⟯ := Module.finrank_pos
  apply LinearDisjoint.of_finrank_coprime
  rcases (by omega : Module.finrank F F⟮α⟯ = 1 ∨ Module.finrank F F⟮α⟯ = 2) with h1 | h2
  · rw [h1]
    exact Nat.coprime_one_left _
  · rw [h2]
    exact Nat.coprime_two_left.mpr hOdd

/-- **Non-Square Galois Avoidance**: if $K/F$ is finite Galois and $d \in F$ is non-square in $K$,
then $F(\alpha)$ (for $\alpha^2 = d$) is linearly disjoint from $K$ over $F$. -/
theorem linearDisjoint_adjoin_sq_of_not_isSquare {d : F} {α : Ω}
    (hα : α ^ 2 = algebraMap F Ω d) (K : IntermediateField F Ω)
    [FiniteDimensional F K] [IsGalois F K] (hnsq : ¬ IsSquare (algebraMap F K d)) :
    F⟮α⟯.LinearDisjoint K := by
  obtain ⟨hfin, hle⟩ := finrank_adjoin_sq_le_two hα
  have _ : FiniteDimensional F F⟮α⟯ := hfin
  rw [linearDisjoint_comm, LinearDisjoint.iff_inf_eq_bot]
  set M : IntermediateField F Ω := K ⊓ F⟮α⟯
  let inc : M →ₗ[F] F⟮α⟯ := (IntermediateField.inclusion (inf_le_right : M ≤ F⟮α⟯)).toLinearMap
  have hinc_inj : Function.Injective inc :=
    (IntermediateField.inclusion (inf_le_right : M ≤ F⟮α⟯)).injective
  have _ : FiniteDimensional F M := FiniteDimensional.of_injective inc hinc_inj
  have hMle := LinearMap.finrank_le_finrank_of_injective hinc_inj
  have hMpos : 0 < Module.finrank F M := Module.finrank_pos
  rcases (by omega : Module.finrank F M = 1 ∨ Module.finrank F M = Module.finrank F F⟮α⟯) with
    h1 | heq
  · exact finrank_eq_one_iff.mp h1
  · exfalso
    have hrange_top : LinearMap.range inc = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinc_inj).trans heq)
    rcases (hrange_top ▸ Submodule.mem_top : (AdjoinSimple.gen F α : F⟮α⟯) ∈ LinearMap.range inc)
      with ⟨m, hm⟩
    have hmK : (m : Ω) ∈ K := (inf_le_left : M ≤ K) m.2
    have hm_val : (m : Ω) = α := congrArg Subtype.val hm
    rw [hm_val] at hmK
    refine hnsq ⟨⟨α, hmK⟩, Subtype.ext ?_⟩
    change algebraMap F Ω d = α * α
    rw [← sq, hα]

end QuadraticAvoidance

section QuadraticLocalGlobalAvoidance

variable {F Ω : Type*} [Field F] [NormedField Ω] [Algebra F Ω]

/-- **Combined Moret-Bailly Conic Splitting, Local Ball Density, and Galois Avoidance**. -/
theorem exists_infinite_conicPoints_linearDisjoint {a b y₀ : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hchar : (2 : F) ≠ 0) {π : F} (hπ0 : 0 < ‖algebraMap F Ω π‖) (hπ1 : ‖algebraMap F Ω π‖ < 1)
    {α : Ω} (hα : α ^ 2 = algebraMap F Ω ((1 - b * y₀ ^ 2) / a)) (K : IntermediateField F Ω)
    [FiniteDimensional F K] [IsGalois F K]
    (hAvoid : Odd (Module.finrank F K) ∨ ¬ IsSquare (algebraMap F K ((1 - b * y₀ ^ 2) / a)))
    {ε : ℝ} (hε : 0 < ε) :
    F⟮α⟯.LinearDisjoint K ∧ {p : F⟮α⟯ × F⟮α⟯ | SmoothConicPoint a b p.1 p.2 ∧
      ((p.1 : Ω), (p.2 : Ω)) ∈ Metric.ball (α, algebraMap F Ω y₀) ε}.Infinite := by
  let hNontriv : NontriviallyNormedField F⟮α⟯ :=
    NontriviallyNormedField.ofNormNeOne ⟨algebraMap F F⟮α⟯ π,
      fun h0 ↦ ne_of_gt hπ0 (by simpa using congrArg (fun z : F⟮α⟯ ↦ ‖(z : Ω)‖) h0), ne_of_lt hπ1⟩
  have hcharE : (2 : F⟮α⟯) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap F F⟮α⟯)).mpr hchar
  have hinf := @infinite_smoothConicPoints_in_ball F F⟮α⟯ _ hNontriv _ a b (AdjoinSimple.gen F α)
    (algebraMap F F⟮α⟯ y₀) (smoothConicPoint_adjoin_fibre_sqrt ha hb hα) hcharE ε hε
  refine ⟨hAvoid.elim (linearDisjoint_adjoin_sq_of_odd_finrank hα K)
      (linearDisjoint_adjoin_sq_of_not_isSquare hα K), hinf.mono ?_⟩
  rintro p ⟨hp1, hp2⟩
  rw [Metric.mem_ball, Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq] at hp2
  refine ⟨hp1, ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  exact hp2

end QuadraticLocalGlobalAvoidance

section ConcreteRationalConic

private lemma zmod3_two_mul_sq_eq_sq :
    ∀ u v : ZMod 3, 2 * u ^ 2 = v ^ 2 → u = 0 ∧ v = 0 := by decide

private lemma zmod3_sq_eq_zero : ∀ u : ZMod 3, u ^ 2 = 0 → u = 0 := by decide

private lemma no_int_two_sq_add_three_sq :
    ∀ n : ℕ, 0 < n → ∀ A B : ℤ, 2 * A ^ 2 + 3 * B ^ 2 ≠ (n : ℤ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn A B heq
    have hmodA : 2 * (A : ZMod 3) ^ 2 = (n : ZMod 3) ^ 2 := by
      have hc := congrArg (Int.cast : ℤ → ZMod 3) heq
      push_cast at hc
      simpa [show (3 : ZMod 3) = 0 by decide] using hc
    obtain ⟨hA0, hn0⟩ := zmod3_two_mul_sq_eq_sq (A : ZMod 3) (n : ZMod 3) hmodA
    obtain ⟨A', rfl⟩ : 3 ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A 3).mp hA0
    obtain ⟨n', rfl⟩ : 3 ∣ n := Int.ofNat_dvd.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) 3).mp (by simpa using hn0))
    have hB_eq : 6 * A' ^ 2 + B ^ 2 = 3 * (n' : ℤ) ^ 2 := by
      push_cast at heq
      linarith
    have hmodB : (B : ZMod 3) ^ 2 = 0 := by
      have hc := congrArg (Int.cast : ℤ → ZMod 3) hB_eq
      push_cast at hc
      simpa [show (6 : ZMod 3) = 0 by decide, show (3 : ZMod 3) = 0 by decide] using hc
    obtain ⟨B', rfl⟩ : 3 ∣ B :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd B 3).mp (zmod3_sq_eq_zero _ hmodB)
    exact ih n' (by omega) (by omega) A' B' (by linarith)

/-- The smooth conic $2 x^2 + 3 y^2 = 1$ admits **no $\mathbb{Q}$-rational points**. -/
theorem not_smoothConicPoint_two_three_rat (x y : ℚ) :
    ¬ SmoothConicPoint (2 : ℚ) (3 : ℚ) x y := by
  rintro ⟨_, _, hxy⟩
  change 2 * x ^ 2 + 3 * y ^ 2 = 1 at hxy
  let d : ℕ := x.den * y.den
  have hmul := congrArg (· * (d : ℚ) ^ 2) hxy
  have hxp : x * (d : ℚ) = ((x.num * y.den : ℤ) : ℚ) := by
    dsimp only [d]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hyp : y * (d : ℚ) = ((y.num * x.den : ℤ) : ℚ) := by
    dsimp only [d]
    push_cast
    rw [mul_comm (x.den : ℚ) (y.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  rw [show (2 * x ^ 2 + 3 * y ^ 2) * (d : ℚ) ^ 2 =
      2 * (x * (d : ℚ)) ^ 2 + 3 * (y * (d : ℚ)) ^ 2 by ring, hxp, hyp, one_mul] at hmul
  exact no_int_two_sq_add_three_sq d (Nat.mul_pos x.pos y.pos) _ _ (by exact_mod_cast hmul)

/-- Over $\mathbb{Q}(\sqrt{2}) \subseteq \mathbb{R}$, $2 x^2 + 3 y^2 = 1$ acquires
$((\sqrt{2})^{-1}, 0)$. -/
theorem smoothConicPoint_two_three_adjoin_sqrt_two :
    SmoothConicPoint (2 : ℚ) (3 : ℚ)
      ((AdjoinSimple.gen ℚ (Real.sqrt 2))⁻¹ : ℚ⟮Real.sqrt 2⟯) (0 : ℚ⟮Real.sqrt 2⟯) :=
  smoothConicPoint_adjoin_sqrt_inv (by norm_num) (by norm_num) (by simp)

/-- Pythagorean rational point $(3/5, 4/5)$ on the smooth unit circle $x^2 + y^2 = 1$. -/
theorem smoothConicPoint_unit_circle_rat :
    SmoothConicPoint (1 : ℚ) (1 : ℚ) (3 / 5 : ℚ) (4 / 5 : ℚ) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

end ConcreteRationalConic

/-! ### Residual Kernel Avoidance Field, Compositum Galois Restriction, and Solvable Towers -/

section ResidualAvoidanceBase

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- The **residual avoidance field** $\Omega^{\ker \rho_1 \cap \ker \rho_2 \cap \ker \chi}$. -/
noncomputable def residualAvoidanceField {H₁ H₂ M : Type*} [Group H₁] [Group H₂] [Group M]
    (ρ₁ : Gal(Ω/F) →* H₁) (ρ₂ : Gal(Ω/F) →* H₂) (χ : Gal(Ω/F) →* M) : IntermediateField F Ω :=
  IntermediateField.fixedField (ρ₁.ker ⊓ ρ₂.ker ⊓ χ.ker)

/-- The compositum $F' \sqcup L$ viewed as an `IntermediateField F' Ω`. -/
noncomputable def compositumExtension (F' L : IntermediateField F Ω) : IntermediateField F' Ω :=
  IntermediateField.extendScalars (le_sup_left : F' ≤ F' ⊔ L)

/-- If $F'/F$ is finite and $L/F$ is finite Galois, then $(F' \sqcup L)/F'$ is Galois. -/
theorem isGalois_compositumExtension (F' L : IntermediateField F Ω)
    [FiniteDimensional F F'] [FiniteDimensional F L] [IsGalois F L] :
    IsGalois F' (compositumExtension F' L) := by
  let S : IntermediateField F Ω := F' ⊔ L
  let L_sub : IntermediateField F S := L.restrict (le_sup_right : L ≤ S)
  let F'_sub : IntermediateField F S := F'.restrict (le_sup_left : F' ≤ S)
  have _ : IsGalois F L_sub := IsGalois.of_algEquiv (restrictAlgEquiv (le_sup_right : L ≤ S))
  have _ : FiniteDimensional F L_sub :=
    (restrictAlgEquiv (le_sup_right : L ≤ S)).toLinearEquiv.finiteDimensional
  have hsup : L_sub ⊔ F'_sub = ⊤ := by
    rw [← lift_inj, lift_top, lift_sup, lift_restrict (le_sup_right : L ≤ S),
      lift_restrict (le_sup_left : F' ≤ S), sup_comm]
  have _ : IsGalois F'_sub S := IsGalois.sup_right L_sub F'_sub hsup
  have _ : FiniteDimensional F'_sub S := Module.Finite.of_restrictScalars_finite F F'_sub S
  let invF' : F'_sub →+* F' :=
    { toFun := fun c ↦ ⟨(c.1 : Ω), (mem_restrict (le_sup_left : F' ≤ S) c.1).mp c.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hinv_inj : Function.Injective invF' := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : F' → Ω) h))
  let idHom : ↥S →+* ↥(compositumExtension F' L) :=
    { toFun := fun w ↦ ⟨w.1, w.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  obtain ⟨T, hTsep, hTsplit⟩ := IsGalois.is_separable_splitting_field F'_sub ↥S
  let T₀ : F'[X] := T.map invF'
  have hroot_mem : ∀ z : ↥S, z ∈ T.rootSet ↥S →
      idHom z ∈ T₀.rootSet ↥(compositumExtension F' L) := by
    intro z hz
    rw [mem_rootSet] at hz ⊢
    refine ⟨fun h0 ↦ hz.1 (Polynomial.map_injective invF' hinv_inj
      (h0.trans (Polynomial.map_zero invF').symm)), ?_⟩
    rw [aeval_def, Polynomial.eval₂_map,
      show (algebraMap ↥F' ↥(compositumExtension F' L)).comp invF' =
        idHom.comp (algebraMap ↥F'_sub ↥S) from rfl,
      ← Polynomial.hom_eval₂, ← aeval_def, hz.2, map_zero]
  have hmem : ∀ z : ↥S, z ∈ Algebra.adjoin F'_sub (T.rootSet ↥S) →
      idHom z ∈ Algebra.adjoin F' (T₀.rootSet ↥(compositumExtension F' L)) := fun _ hz ↦
    Algebra.adjoin_induction (fun z hz ↦ Algebra.subset_adjoin (hroot_mem z hz))
      (fun c ↦ Subalgebra.algebraMap_mem _ (invF' c))
      (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hz
  have hT₀split : T₀.IsSplittingField F' ↥(compositumExtension F' L) :=
    ⟨by
        change Splits ((T.map invF').map (algebraMap F' ↥(compositumExtension F' L)))
        rw [Polynomial.map_map,
          show (algebraMap ↥F' ↥(compositumExtension F' L)).comp invF' =
            idHom.comp (algebraMap ↥F'_sub ↥S) from rfl, ← Polynomial.map_map]
        exact hTsplit.1.map idHom,
      eq_top_iff.mpr fun y _ ↦ hmem ⟨y.1, y.2⟩ (hTsplit.2 ▸ Algebra.mem_top)⟩
  have _ : T₀.IsSplittingField F' ↥(compositumExtension F' L) := hT₀split
  exact IsGalois.of_separable_splitting_field (p := T₀) hTsep.map

/-- **Compositum Galois Restriction Isomorphism (`MulEquiv`)**: when $L/F$ is finite Galois,
$F'/F$ is finite, and $F'$ is linearly disjoint from $L$, restriction gives
$\mathrm{Gal}((F' \sqcup L)/F') \simeq \mathrm{Gal}(L/F)$. -/
noncomputable def compositumGalRestrictEquiv {F' L : IntermediateField F Ω}
    [FiniteDimensional F F'] [FiniteDimensional F L] [IsGalois F L]
    (hDisj : F'.LinearDisjoint L) : Gal(compositumExtension F' L/F') ≃* Gal(L/F) := by
  let S : IntermediateField F Ω := F' ⊔ L
  let L_sub : IntermediateField F S := L.restrict (le_sup_right : L ≤ S)
  let F'_sub : IntermediateField F S := F'.restrict (le_sup_left : F' ≤ S)
  let eL : L ≃ₐ[F] L_sub :=
    { toFun := fun x ↦
        ⟨⟨(x : Ω), (le_sup_right : L ≤ S) x.2⟩, (mem_restrict (le_sup_right : L ≤ S) _).mpr x.2⟩
      invFun := fun y ↦ ⟨(y.1 : Ω), (mem_restrict (le_sup_right : L ≤ S) y.1).mp y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have _ : IsGalois F L_sub := IsGalois.of_algEquiv eL
  have _ : FiniteDimensional F L_sub := eL.toLinearEquiv.finiteDimensional
  have hsup : L_sub ⊔ F'_sub = ⊤ := by
    rw [← lift_inj, lift_top, lift_sup, lift_restrict (le_sup_right : L ≤ S),
      lift_restrict (le_sup_left : F' ≤ S), sup_comm]
  have hinf : L_sub ⊓ F'_sub = ⊥ := by
    rw [← lift_inj, lift_bot, lift_inf, lift_restrict (le_sup_right : L ≤ S),
      lift_restrict (le_sup_left : F' ≤ S), inf_comm]
    exact hDisj.inf_eq_bot
  have _ : IsGalois F'_sub S := IsGalois.sup_right L_sub F'_sub hsup
  have _ : FiniteDimensional F'_sub S := Module.Finite.of_restrictScalars_finite F F'_sub S
  let eqv_mid : Gal(S/F'_sub) ≃* Gal(L_sub/F) :=
    MulEquiv.ofBijective (IntermediateField.restrictRestrictAlgEquivMapHom F L_sub F'_sub S)
      ⟨IntermediateField.restrictRestrictAlgEquivMapHom_injective L_sub F'_sub hsup,
        IntermediateField.restrictRestrictAlgEquivMapHom_surjective L_sub F'_sub hinf⟩
  let eqv_right : Gal(L_sub/F) ≃* Gal(L/F) :=
    { toFun := fun τ ↦ (eL.trans τ).trans eL.symm
      invFun := fun τ ↦ (eL.symm.trans τ).trans eL
      left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.trans_apply]
      right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ by simp [AlgEquiv.trans_apply]
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ by
        simp [AlgEquiv.mul_apply, AlgEquiv.trans_apply] }
  let eqv_left : Gal(compositumExtension F' L/F') ≃* Gal(S/F'_sub) :=
    { toFun := fun σ ↦
        { toRingEquiv := σ.toRingEquiv
          commutes' := fun c ↦
            σ.commutes ⟨(c : Ω), (mem_restrict (le_sup_left : F' ≤ S) c.1).mp c.2⟩ }
      invFun := fun σ ↦
        { toRingEquiv := σ.toRingEquiv
          commutes' := fun c ↦ σ.commutes ⟨⟨(c : Ω), (le_sup_left : F' ≤ S) c.2⟩,
            (mem_restrict (le_sup_left : F' ≤ S) _).mpr c.2⟩ }
      left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
      right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  exact (eqv_left.trans eqv_mid).trans eqv_right

/-- Pointwise action formula for `compositumGalRestrictEquiv`. -/
theorem compositumGalRestrictEquiv_apply {F' L : IntermediateField F Ω}
    [FiniteDimensional F F'] [FiniteDimensional F L] [IsGalois F L]
    (hDisj : F'.LinearDisjoint L) (σ : Gal(compositumExtension F' L/F')) (x : L) :
    ((compositumGalRestrictEquiv hDisj σ x : L) : Ω) =
      ((σ ⟨(x : Ω), (le_sup_right : L ≤ F' ⊔ L) x.2⟩ : compositumExtension F' L) : Ω) := by
  let S : IntermediateField F Ω := F' ⊔ L
  let L_sub : IntermediateField F S := L.restrict (le_sup_right : L ≤ S)
  have _ : IsGalois F L_sub := IsGalois.of_algEquiv (restrictAlgEquiv (le_sup_right : L ≤ S))
  let τ : Gal(S/F) :=
    { toRingEquiv := σ.toRingEquiv, commutes' := fun c ↦ σ.commutes (algebraMap F F' c) }
  let y : L_sub :=
    ⟨⟨(x : Ω), (le_sup_right : L ≤ S) x.2⟩, (mem_restrict (le_sup_right : L ≤ S) _).mpr x.2⟩
  exact congrArg (Subtype.val : S → Ω) (AlgEquiv.restrictNormal_commutes τ L_sub y)

/-- Base-change restriction $\rho|_{F'} : \mathrm{Gal}(\Omega/F') \to \mathrm{GL}(V)$ of a
representation $\rho$ of $\mathrm{Gal}(L/F)$ inside $\Omega/F$. -/
noncomputable def restrictGalRep {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (F' L : IntermediateField F Ω) [Normal F L]
    (ρ : Representation k Gal(L/F) V) : Representation k Gal(Ω/F') V :=
  (ρ.comp (AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) L)).comp
    (AlgEquiv.restrictScalarsHom (S := F') F)

@[simp]
theorem restrictGalRep_eq_comp {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (F' L : IntermediateField F Ω) [Normal F L] (ρ : Representation k Gal(L/F) V) :
    restrictGalRep F' L ρ =
      ρ.comp (IntermediateField.restrictRestrictAlgEquivMapHom F L F' Ω) := by
  ext σ v
  rfl

end ResidualAvoidanceBase

/-- Inside a finite extension $\Omega/F$, `residualAvoidanceField ρ₁ ρ₂ χ` is the compositum
$\Omega^{\ker \rho_1} \sqcup \Omega^{\ker \rho_2} \sqcup \Omega^{\ker \chi}$. -/
theorem residualAvoidanceField_eq_sup {F Ω H₁ H₂ M : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [FiniteDimensional F Ω] [Group H₁] [Group H₂] [Group M]
    (ρ₁ : Gal(Ω/F) →* H₁) (ρ₂ : Gal(Ω/F) →* H₂) (χ : Gal(Ω/F) →* M) :
    residualAvoidanceField ρ₁ ρ₂ χ =
      IntermediateField.fixedField ρ₁.ker ⊔ IntermediateField.fixedField ρ₂.ker ⊔
        IntermediateField.fixedField χ.ker := by
  rw [residualAvoidanceField, Subgroup.fixedField_inf, Subgroup.fixedField_inf]

/-- Inside a Galois extension $\Omega/F$, `residualAvoidanceField ρ₁ ρ₂ χ` is Galois over $F$. -/
theorem isGalois_residualAvoidanceField {F Ω H₁ H₂ M : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [IsGalois F Ω] [Group H₁] [Group H₂] [Group M]
    (ρ₁ : Gal(Ω/F) →* H₁) (ρ₂ : Gal(Ω/F) →* H₂) (χ : Gal(Ω/F) →* M) :
    IsGalois F (residualAvoidanceField ρ₁ ρ₂ χ) :=
  IsGalois.of_fixedField_normal_subgroup (ρ₁.ker ⊓ ρ₂.ker ⊓ χ.ker)

/-- Ambient Galois restriction $\mathrm{Gal}(\Omega/F') \to \mathrm{Gal}(L/F)$ is surjective when
$F'$ is linearly disjoint from $L$ inside a finite Galois extension $\Omega/F$. -/
theorem ambientGalRestrictHom_surjective {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [FiniteDimensional F Ω] [IsGalois F Ω] {F' L : IntermediateField F Ω}
    (hDisj : F'.LinearDisjoint L) [Normal F L] :
    Function.Surjective (IntermediateField.restrictRestrictAlgEquivMapHom F L F' Ω) :=
  IntermediateField.restrictRestrictAlgEquivMapHom_surjective L F' hDisj.symm.inf_eq_bot

/-! ### Matrix Representations, Determinants, Invariants, and Endomorphism Algebras -/

section MatrixAndSurjectivePreservation

private theorem monoidHom_range_comp_of_surjective {G' G H : Type*} [Group G'] [Group G] [Group H]
    (f : G →* H) {π : G' →* G} (hπ : Function.Surjective π) : (f.comp π).range = f.range := by
  ext y
  simp only [MonoidHom.mem_range, MonoidHom.comp_apply]
  refine ⟨fun ⟨g', hg'⟩ ↦ ⟨π g', hg'⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨g', rfl⟩ := hπ g
  exact ⟨g', hg⟩

/-- Canonical linear representation on $n \to k$ associated to $\rho : G \to \mathrm{GL}_n(k)$. -/
noncomputable def matrixRepresentation {G n k : Type*} [Monoid G] [Fintype n] [DecidableEq n]
    [CommRing k] (ρ : G →* Matrix.GeneralLinearGroup n k) : Representation k G (n → k) :=
  (Matrix.toLinAlgEquiv' (n := n) (R := k)).toMonoidHom.comp
    ((Units.coeHom (Matrix n n k)).comp ρ)

@[simp]
theorem matrixRepresentation_comp {G' G n k : Type*} [Monoid G'] [Monoid G] [Fintype n]
    [DecidableEq n] [CommRing k] (ρ : G →* Matrix.GeneralLinearGroup n k) (π : G' →* G) :
    matrixRepresentation (ρ.comp π) = (matrixRepresentation ρ).comp π := by
  ext g v i
  rfl

/-- Determinant character $\mathrm{det} \circ \rho : G \to k^\times$ of a matrix representation. -/
noncomputable def detCharacter {G n k : Type*} [Monoid G] [Fintype n] [DecidableEq n] [CommRing k]
    (ρ : G →* Matrix.GeneralLinearGroup n k) : G →* kˣ :=
  Matrix.GeneralLinearGroup.det.comp ρ

@[simp]
theorem detCharacter_comp {G' G n k : Type*} [Monoid G'] [Monoid G] [Fintype n] [DecidableEq n]
    [CommRing k] (ρ : G →* Matrix.GeneralLinearGroup n k) (π : G' →* G) :
    detCharacter (ρ.comp π) = (detCharacter ρ).comp π := rfl

/-- Surjective pullback preserves exact invariant subspaces. -/
theorem invariants_comp_of_surjective {k G' G V : Type*} [CommRing k] [Group G'] [Group G]
    [AddCommGroup V] [Module k V] {π : G' →* G} (hπ : Function.Surjective π)
    (τ : Representation k G V) :
    Representation.invariants (τ.comp π) = Representation.invariants τ := by
  ext v
  simp only [Representation.mem_invariants]
  refine ⟨fun hv g ↦ ?_, fun hv g' ↦ hv (π g')⟩
  obtain ⟨g', rfl⟩ := hπ g
  exact hv g'

/-- Surjective pullback induces a linear isomorphism on intertwining-map spaces. -/
def intertwiningMapResEquiv {k G' G V₁ V₂ : Type*} [CommSemiring k] [Monoid G'] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    {π : G' →* G} (hπ : Function.Surjective π)
    (τ₁ : Representation k G V₁) (τ₂ : Representation k G V₂) :
    Representation.IntertwiningMap (τ₁.comp π) (τ₂.comp π) ≃ₗ[k]
      Representation.IntertwiningMap τ₁ τ₂ where
  toFun f :=
    { toLinearMap := f.toLinearMap
      isIntertwining' := fun g ↦ by
        obtain ⟨g', rfl⟩ := hπ g
        exact f.isIntertwining' g' }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := f.res π
  left_inv f := Representation.IntertwiningMap.ext
    (by simp [Representation.IntertwiningMap.toLinearMap_res])
  right_inv f := Representation.IntertwiningMap.ext
    (by simp [Representation.IntertwiningMap.toLinearMap_res])

/-- Surjective pullback induces a $k$-algebra isomorphism of endomorphism algebras. -/
def endomorphismAlgResEquiv {k G' G V : Type*} [CommSemiring k] [Monoid G'] [Monoid G]
    [AddCommMonoid V] [Module k V] {π : G' →* G} (hπ : Function.Surjective π)
    (τ : Representation k G V) :
    Representation.IntertwiningMap (τ.comp π) (τ.comp π) ≃ₐ[k]
      Representation.IntertwiningMap τ τ :=
  AlgEquiv.ofLinearEquiv (intertwiningMapResEquiv hπ τ τ)
    (Representation.IntertwiningMap.ext rfl) (fun _ _ ↦ Representation.IntertwiningMap.ext rfl)

end MatrixAndSurjectivePreservation

/-- **Simultaneous Multi-Representation Matrix, Determinant, and Irreducibility Preservation**
under linearly disjoint Galois base change $F'/F$. -/
theorem simultaneous_linearDisjoint_matrix_preservation
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [FiniteDimensional F Ω] [IsGalois F Ω]
    {F' L : IntermediateField F Ω} [IsGalois F L] (hDisj : F'.LinearDisjoint L)
    {n₁ n₂ k₁ k₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Field k₁] [Field k₂] (ρ₁ : Gal(L/F) →* Matrix.GeneralLinearGroup n₁ k₁)
    (ρ₂ : Gal(L/F) →* Matrix.GeneralLinearGroup n₂ k₂) :
    let π := IntermediateField.restrictRestrictAlgEquivMapHom F L F' Ω
    (ρ₁.comp π).range = ρ₁.range ∧ (ρ₂.comp π).range = ρ₂.range ∧
      (detCharacter (ρ₁.comp π)).range = (detCharacter ρ₁).range ∧
      (detCharacter (ρ₂.comp π)).range = (detCharacter ρ₂).range ∧
      (Representation.IsIrreducible (matrixRepresentation (ρ₁.comp π)) ↔
        Representation.IsIrreducible (matrixRepresentation ρ₁)) ∧
      (Representation.IsIrreducible (matrixRepresentation (ρ₂.comp π)) ↔
        Representation.IsIrreducible (matrixRepresentation ρ₂)) := by
  intro π
  have hsurj : Function.Surjective π := ambientGalRestrictHom_surjective hDisj
  exact ⟨monoidHom_range_comp_of_surjective ρ₁ hsurj, monoidHom_range_comp_of_surjective ρ₂ hsurj,
    monoidHom_range_comp_of_surjective (detCharacter ρ₁) hsurj,
    monoidHom_range_comp_of_surjective (detCharacter ρ₂) hsurj,
    π.isIrreducible_comp_surjective_iff hsurj (matrixRepresentation ρ₁),
    π.isIrreducible_comp_surjective_iff hsurj (matrixRepresentation ρ₂)⟩

/-- **Simultaneous Invariant-Subspace and Endomorphism-Algebra Preservation** under linearly
disjoint Galois base change $F'/F$. -/
theorem simultaneous_linearDisjoint_invariants_and_endomorphisms
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [FiniteDimensional F Ω] [IsGalois F Ω]
    {F' L : IntermediateField F Ω} [IsGalois F L] (hDisj : F'.LinearDisjoint L)
    {n₁ n₂ k₁ k₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Field k₁] [Field k₂] (ρ₁ : Gal(L/F) →* Matrix.GeneralLinearGroup n₁ k₁)
    (ρ₂ : Gal(L/F) →* Matrix.GeneralLinearGroup n₂ k₂) :
    let π := IntermediateField.restrictRestrictAlgEquivMapHom F L F' Ω
    Representation.invariants (matrixRepresentation (ρ₁.comp π)) =
        Representation.invariants (matrixRepresentation ρ₁) ∧
      Representation.invariants (matrixRepresentation (ρ₂.comp π)) =
        Representation.invariants (matrixRepresentation ρ₂) ∧
      Nonempty (Representation.IntertwiningMap (matrixRepresentation (ρ₁.comp π))
        (matrixRepresentation (ρ₁.comp π)) ≃ₐ[k₁]
        Representation.IntertwiningMap (matrixRepresentation ρ₁) (matrixRepresentation ρ₁)) ∧
      Nonempty (Representation.IntertwiningMap (matrixRepresentation (ρ₂.comp π))
        (matrixRepresentation (ρ₂.comp π)) ≃ₐ[k₂]
        Representation.IntertwiningMap (matrixRepresentation ρ₂) (matrixRepresentation ρ₂)) := by
  intro π
  have hsurj : Function.Surjective π := ambientGalRestrictHom_surjective hDisj
  exact ⟨invariants_comp_of_surjective hsurj (matrixRepresentation ρ₁),
    invariants_comp_of_surjective hsurj (matrixRepresentation ρ₂),
    ⟨endomorphismAlgResEquiv hsurj (matrixRepresentation ρ₁)⟩,
    ⟨endomorphismAlgResEquiv hsurj (matrixRepresentation ρ₂)⟩⟩

section SolvableTowerClosure

/-- **Solvability Equivalence in a Normal Field Tower**. -/
theorem isSolvable_gal_tower_iff (F F' F'' : Type*) [Field F] [Field F'] [Field F'']
    [Algebra F F'] [Algebra F F''] [Algebra F' F''] [IsScalarTower F F' F'']
    [Normal F F'] [Normal F F''] :
    Group.IsSolvable Gal(F''/F) ↔
      Group.IsSolvable Gal(F''/F') ∧ Group.IsSolvable Gal(F'/F) :=
  ⟨fun _ ↦ ⟨Group.isSolvable_of_isSolvable_injective (AlgEquiv.restrictScalarsHom_injective F),
      Group.isSolvable_of_surjective (AlgEquiv.restrictNormalHom_surjective F'')⟩,
    fun ⟨hTop, hBot⟩ ↦ Group.isSolvable_of_ker_le_range (AlgEquiv.restrictScalarsHom (S := F') F)
      (AlgEquiv.restrictNormalHom (F := F) (K₁ := F'') F')
      (AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom F F' F'').ge
      (hG' := hTop) (hG'' := hBot)⟩

/-- The compositum of two normal solvable extensions has solvable Galois group. -/
theorem isSolvable_gal_sup {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (F₁ F₂ : IntermediateField F Ω) [Normal F F₁] [Normal F F₂]
    [Group.IsSolvable Gal(F₁/F)] [Group.IsSolvable Gal(F₂/F)] :
    Group.IsSolvable Gal(↥(F₁ ⊔ F₂)/F) :=
  Group.isSolvable_of_isSolvable_injective
    (IntermediateField.restrictNormalHomSupProd_injective F₁ F₂)

/-- **Tower Closure of Solvable Linearly Disjoint Extensions**. -/
theorem solvable_linearDisjoint_tower_closure {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {F' F'' L : IntermediateField F Ω} (hF'F'' : F' ≤ F'')
    [FiniteDimensional F F'] [FiniteDimensional F F''] [FiniteDimensional F L]
    [Normal F F'] [Normal F F''] [hSolv₁ : Group.IsSolvable Gal(F'/F)]
    [hSolv₂ : Group.IsSolvable Gal(IntermediateField.extendScalars hF'F''/F')]
    (hDisj₁ : F'.LinearDisjoint L)
    (hDisj₂ : (IntermediateField.extendScalars hF'F'').LinearDisjoint (compositumExtension F' L)) :
    Group.IsSolvable Gal(F''/F) ∧ F''.LinearDisjoint L := by
  let E₂ : IntermediateField F' Ω := IntermediateField.extendScalars hF'F''
  have hSolvFull : Group.IsSolvable Gal(F''/F) := by
    let hEqv : Gal(F''/F) →* Gal(E₂/F) := ⟨⟨fun σ ↦ σ, rfl⟩, fun _ _ ↦ rfl⟩
    have _ : Normal F E₂ := by
      change Normal F F''
      infer_instance
    have _ : Group.IsSolvable Gal(E₂/F) :=
      (isSolvable_gal_tower_iff F F' E₂).mpr ⟨hSolv₂, hSolv₁⟩
    exact Group.isSolvable_of_isSolvable_injective (f := hEqv) fun _ _ h ↦ h
  refine ⟨hSolvFull, LinearDisjoint.of_finrank_sup ?_⟩
  have hsup_eq :
      IntermediateField.restrictScalars F (E₂ ⊔ compositumExtension F' L) = F'' ⊔ L := by
    ext x
    simp only [mem_restrictScalars]
    refine ⟨fun hx ↦ (sup_le (fun _ hz ↦ le_sup_left (b := L) hz)
        (fun _ hz ↦ sup_le_sup_right hF'F'' L hz) : E₂ ⊔ compositumExtension F' L ≤
        IntermediateField.extendScalars (hF'F''.trans le_sup_left : F' ≤ F'' ⊔ L)) hx,
      fun hx ↦ (sup_le (fun _ hz ↦ le_sup_left (b := compositumExtension F' L) hz)
        (fun _ hz ↦ le_sup_right (a := E₂) (le_sup_right (a := F') hz)) :
        F'' ⊔ L ≤ IntermediateField.restrictScalars F (E₂ ⊔ compositumExtension F' L)) hx⟩
  have hdeg_comp : Module.finrank F' (compositumExtension F' L) = Module.finrank F L := by
    have hmul := Module.finrank_mul_finrank F F' (compositumExtension F' L)
    rw [show Module.finrank F (compositumExtension F' L) =
        Module.finrank F F' * Module.finrank F L from hDisj₁.finrank_sup] at hmul
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  have hmul_full := (Module.finrank_mul_finrank F F' ↥(E₂ ⊔ compositumExtension F' L)).trans
    (Subalgebra.equivOfEq _ _
      (congrArg IntermediateField.toSubalgebra hsup_eq)).toLinearEquiv.finrank_eq
  calc
    Module.finrank F ↥(F'' ⊔ L) =
        Module.finrank F F' * Module.finrank F' ↥(E₂ ⊔ compositumExtension F' L) := hmul_full.symm
    _ = Module.finrank F F' * (Module.finrank F' E₂ * Module.finrank F L) := by
        rw [hDisj₂.finrank_sup, hdeg_comp]
    _ = (Module.finrank F F' * Module.finrank F' E₂) * Module.finrank F L := by ring
    _ = Module.finrank F F'' * Module.finrank F L := by
        rw [Module.finrank_mul_finrank F F' E₂]
        rfl

end SolvableTowerClosure

/-! ### The Taylor--HSBT Family-Fiber Two-Prime Congruence Bridge -/

section RepresentationEquivTransport

/-- Order isomorphism of subrepresentation lattices induced by $e : r \simeq r'$. -/
def subrepresentationEquivOrderIso {k G V W : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    {r : Representation k G V} {r' : Representation k G W} (e : r.Equiv r') :
    Subrepresentation r ≃o Subrepresentation r' where
  toFun S :=
    { toSubmodule := S.toSubmodule.map e.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := fun g _ ⟨v, hv, hvw⟩ ↦ ⟨r g v, S.apply_mem_toSubmodule g hv,
        (Representation.IntertwiningMap.isIntertwining r r' e.toIntertwiningMap g v).trans
          (congrArg (r' g) hvw)⟩ }
  invFun T :=
    { toSubmodule := T.toSubmodule.map e.symm.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := fun g _ ⟨w, hw, hwv⟩ ↦ ⟨r' g w, T.apply_mem_toSubmodule g hw,
        (Representation.IntertwiningMap.isIntertwining r' r e.symm.toIntertwiningMap g w).trans
          (congrArg (r g) hwv)⟩ }
  left_inv S := Subrepresentation.toSubmodule_injective <| Submodule.ext fun _ ↦ by simp
  right_inv T := Subrepresentation.toSubmodule_injective <| Submodule.ext fun _ ↦ by simp
  map_rel_iff' := fun {S₁ S₂} ↦ by
    rw [← Subrepresentation.toSubmodule_le_toSubmodule,
      ← Subrepresentation.toSubmodule_le_toSubmodule]
    exact Submodule.map_le_map_iff_of_injective e.toLinearEquiv.injective
      (p := S₁.toSubmodule) (q := S₂.toSubmodule)

/-- Representation equivalence preserves irreducibility. -/
theorem isIrreducible_of_equiv {k G V W : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {r : Representation k G V} {r' : Representation k G W} (e : r.Equiv r')
    (hIrr : Representation.IsIrreducible r) : Representation.IsIrreducible r' :=
  (subrepresentationEquivOrderIso e).isSimpleOrder_iff.mp hIrr

/-- Conjugation $k$-algebra isomorphism $\mathrm{End}_G(r) \simeq_k \mathrm{End}_G(r')$. -/
def endomorphismAlgEquivOfEquiv {k G V W : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    {r : Representation k G V} {r' : Representation k G W} (e : r.Equiv r') :
    Representation.IntertwiningMap r r ≃ₐ[k] Representation.IntertwiningMap r' r' where
  toFun f := (e.toIntertwiningMap.comp f).comp e.symm.toIntertwiningMap
  invFun g := (e.symm.toIntertwiningMap.comp g).comp e.toIntertwiningMap
  left_inv _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)
  right_inv _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)
  map_mul' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)
  map_add' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ by simp)
  commutes' _ := Representation.IntertwiningMap.ext
    (LinearMap.ext fun _ ↦ by simp [Representation.IntertwiningMap.algebraMap_apply])

end RepresentationEquivTransport

section TaylorHSBTCongruenceBridge

universe u

/-- Canonical restriction homomorphism $\mathrm{Gal}(\Omega/E) \to \mathrm{Gal}(\Omega/\perp)$. -/
def botGalRestrictHom {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω]
    (E : IntermediateField F Ω) : Gal(Ω/E) →* Gal(Ω/(⊥ : IntermediateField F Ω)) where
  toFun g :=
    { toRingEquiv := g.toRingEquiv
      commutes' := fun c ↦ by
        obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp c.2
        change g (c : Ω) = (c : Ω)
        rw [← hx, IsScalarTower.algebraMap_apply F E Ω x]
        exact g.commutes (algebraMap F E x) }
  map_one' := AlgEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ rfl

/-- **Intrinsic Family-Fiber Congruence Theorem**. -/
theorem familyFiber_irreducibility_and_endomorphism_bridge
    {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [FiniteDimensional F Ω] [IsGalois F Ω]
    {F' L : IntermediateField F Ω} [IsGalois F L] (hDisj : F'.LinearDisjoint L)
    {k₁ k₂ V₁ V₂ W₁ W₂ : Type u} [Field k₁] [Field k₂]
    [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
    [AddCommGroup W₁] [Module k₁ W₁] [AddCommGroup W₂] [Module k₂ W₂]
    (ρ₁ : Representation k₁ Gal(L/F) V₁) (ρ₂ : Representation k₂ Gal(L/F) V₂)
    (hIrr₁ : Representation.IsIrreducible ρ₁) (hIrr₂ : Representation.IsIrreducible ρ₂)
    (r₁ : Representation k₁ Gal(Ω/F') W₁) (r₂ : Representation k₂ Gal(Ω/F') W₂)
    (e₁ : r₁.Equiv (restrictGalRep F' L ρ₁)) (e₂ : r₂.Equiv (restrictGalRep F' L ρ₂)) :
    Representation.IsIrreducible (restrictGalRep F' L ρ₁) ∧
      Representation.IsIrreducible r₁ ∧ Representation.IsIrreducible r₂ ∧
      Nonempty (Representation.IntertwiningMap r₁ r₁ ≃ₐ[k₁] Representation.IntertwiningMap ρ₁ ρ₁) ∧
      Nonempty (Representation.IntertwiningMap r₂ r₂ ≃ₐ[k₂]
        Representation.IntertwiningMap ρ₂ ρ₂) := by
  let π := IntermediateField.restrictRestrictAlgEquivMapHom F L F' Ω
  have hsurj : Function.Surjective π := ambientGalRestrictHom_surjective hDisj
  have hcomp₁ : restrictGalRep F' L ρ₁ = ρ₁.comp π := restrictGalRep_eq_comp F' L ρ₁
  have hcomp₂ : restrictGalRep F' L ρ₂ = ρ₂.comp π := restrictGalRep_eq_comp F' L ρ₂
  have hResIrr₁ : Representation.IsIrreducible (restrictGalRep F' L ρ₁) :=
    hcomp₁ ▸ (π.isIrreducible_comp_surjective_iff hsurj ρ₁).mpr hIrr₁
  have hResIrr₂ : Representation.IsIrreducible (restrictGalRep F' L ρ₂) :=
    hcomp₂ ▸ (π.isIrreducible_comp_surjective_iff hsurj ρ₂).mpr hIrr₂
  have he₁ := endomorphismAlgEquivOfEquiv e₁
  rw [hcomp₁] at he₁
  have he₂ := endomorphismAlgEquivOfEquiv e₂
  rw [hcomp₂] at he₂
  exact ⟨hResIrr₁, isIrreducible_of_equiv e₁.symm hResIrr₁,
    isIrreducible_of_equiv e₂.symm hResIrr₂,
    ⟨he₁.trans (endomorphismAlgResEquiv hsurj ρ₁)⟩, ⟨he₂.trans (endomorphismAlgResEquiv hsurj ρ₂)⟩⟩

/-- Coprime-order tameness: `Set.range σ` is finite of cardinality invertible in $k$. -/
def HasCoprimeImageOrder {k G W : Type u} [Field k] [Group G] [AddCommGroup W] [Module k W]
    (σ : Representation k G W) : Prop :=
  Finite (Set.range σ) ∧ (Nat.card (Set.range σ) : k) ≠ 0

/-- Solvable-image predicate: the operator-image group `σ.toHomUnits.range` is solvable. -/
def HasSolvableImage {k G W : Type u} [CommSemiring k] [Group G] [AddCommGroup W] [Module k W]
    (σ : Representation k G W) : Prop :=
  Group.IsSolvable σ.toHomUnits.range

private noncomputable def unitsRangeEquivRange {k G W : Type u} [Field k] [Group G]
    [AddCommGroup W] [Module k W] (τ : Representation k G W) :
    τ.toHomUnits.range ≃ Set.range τ :=
  Equiv.ofBijective (fun u ↦ ⟨(u.1 : W →ₗ[k] W), by
    rcases u.2 with ⟨g, hg⟩
    exact ⟨g, by simpa using congrArg Units.val hg⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h)),
      fun ⟨_, g, hg⟩ ↦ ⟨⟨τ.toHomUnits g, g, rfl⟩, Subtype.ext hg⟩⟩

/-- Surjective group pullback induces a multiplicative isomorphism of operator-image groups. -/
noncomputable def homUnitsRangeMulEquivOfSurjective {k G' G V : Type u} [CommSemiring k]
    [Group G'] [Group G] [AddCommGroup V] [Module k V] {π : G' →* G}
    (hπ : Function.Surjective π) (τ : Representation k G V) :
    (τ.comp π).toHomUnits.range ≃* τ.toHomUnits.range where
  toFun u := ⟨u.1, by
    rcases u.2 with ⟨g', hg'⟩
    exact ⟨π g', Units.ext (by simpa using congrArg Units.val hg')⟩⟩
  invFun u := ⟨u.1, by
    rcases u.2 with ⟨g, hg⟩
    obtain ⟨g', rfl⟩ := hπ g
    exact ⟨g', Units.ext (by simpa using congrArg Units.val hg)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Representation equivalence induces a multiplicative isomorphism of operator-image groups. -/
noncomputable def homUnitsRangeMulEquivOfEquiv {k G V W : Type u} [CommSemiring k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {r : Representation k G V} {r' : Representation k G W} (e : r.Equiv r') :
    r.toHomUnits.range ≃* r'.toHomUnits.range := by
  let conjRing : (V →ₗ[k] V) ≃+* (W →ₗ[k] W) :=
    { toFun := fun f ↦ (e.toLinearEquiv.toLinearMap.comp f).comp e.symm.toLinearEquiv.toLinearMap
      invFun := fun f ↦ (e.symm.toLinearEquiv.toLinearMap.comp f).comp e.toLinearEquiv.toLinearMap
      left_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  have hmap : ∀ g : G, Units.map conjRing.toMonoidHom (r.toHomUnits g) = r'.toHomUnits g :=
    fun g ↦ Units.ext <| LinearMap.ext fun w ↦ by
      have hi := Representation.IntertwiningMap.isIntertwining r r' e.toIntertwiningMap g (e.symm w)
      simp only [Representation.Equiv.coe_toIntertwiningMap] at hi
      exact hi.trans (congrArg (r' g) (e.apply_symm_apply w))
  exact
    { toFun := fun u ↦ ⟨Units.map conjRing.toMonoidHom u.1, by
        rcases u.2 with ⟨g, hg⟩
        exact ⟨g, (hmap g).symm.trans (congrArg _ hg)⟩⟩
      invFun := fun u ↦ ⟨Units.map conjRing.symm.toMonoidHom u.1, by
        rcases u.2 with ⟨g, hg⟩
        have h := congrArg (fun x : (W →ₗ[k] W)ˣ ↦ (Units.map conjRing.symm.toMonoidHom x).val) hg
        exact ⟨g, Units.ext (by simpa [← hmap g] using h)⟩⟩
      left_inv := fun u ↦ Subtype.ext <| Units.ext <| conjRing.left_inv u.1.val
      right_inv := fun u ↦ Subtype.ext <| Units.ext <| conjRing.right_inv u.1.val
      map_mul' := fun u₁ u₂ ↦ Subtype.ext (map_mul (Units.map conjRing.toMonoidHom) u₁.1 u₂.1) }

/-- Restriction along any group homomorphism preserves `HasCoprimeImageOrder`. -/
theorem HasCoprimeImageOrder.comp {k G' G W : Type u} [Field k] [Group G'] [Group G]
    [AddCommGroup W] [Module k W] {σ : Representation k G W} (π : G' →* G)
    (h : HasCoprimeImageOrder σ) : HasCoprimeImageOrder (σ.comp π) := by
  rcases h with ⟨hFin, hNe⟩
  have hsub : (σ.comp π).toHomUnits.range ≤ σ.toHomUnits.range := fun _ ⟨g', hg'⟩ ↦
    ⟨π g', Units.ext (by simpa using congrArg Units.val hg')⟩
  have eTop := unitsRangeEquivRange σ
  have eSub := unitsRangeEquivRange (σ.comp π)
  have _ : Finite σ.toHomUnits.range := Finite.of_equiv _ eTop.symm
  have hinj : Function.Injective (Subgroup.inclusion hsub) := Subgroup.inclusion_injective hsub
  have _ : Finite (σ.comp π).toHomUnits.range := Finite.of_injective _ hinj
  refine ⟨Finite.of_equiv _ eSub, ?_⟩
  rw [← Nat.card_congr eSub]
  rcases Subgroup.card_dvd_of_injective _ hinj with ⟨m, hm⟩
  rw [Nat.card_congr eTop] at hm
  exact fun hzero ↦ hNe (by rw [hm, Nat.cast_mul, hzero, zero_mul])

/-- Representation equivalence preserves `HasCoprimeImageOrder`. -/
theorem HasCoprimeImageOrder.of_equiv {k G W₁ W₂ : Type u} [Field k] [Group G]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (e : σ₁.Equiv σ₂) (h : HasCoprimeImageOrder σ₁) : HasCoprimeImageOrder σ₂ := by
  rcases h with ⟨hFin, hNe⟩
  let eqv := ((unitsRangeEquivRange σ₁).symm.trans (homUnitsRangeMulEquivOfEquiv e).toEquiv).trans
    (unitsRangeEquivRange σ₂)
  exact ⟨Finite.of_equiv _ eqv, by rwa [← Nat.card_congr eqv]⟩

/-- Restriction along any group homomorphism preserves `HasSolvableImage`. -/
theorem HasSolvableImage.comp {k G' G W : Type u} [CommSemiring k] [Group G'] [Group G]
    [AddCommGroup W] [Module k W] {σ : Representation k G W} (π : G' →* G)
    (h : HasSolvableImage σ) : HasSolvableImage (σ.comp π) := by
  have _ : Group.IsSolvable σ.toHomUnits.range := h
  have hsub : (σ.comp π).toHomUnits.range ≤ σ.toHomUnits.range := fun _ ⟨g', hg'⟩ ↦
    ⟨π g', Units.ext (by simpa using congrArg Units.val hg')⟩
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hsub)

/-- Representation equivalence preserves `HasSolvableImage`. -/
theorem HasSolvableImage.of_equiv {k G W₁ W₂ : Type u} [CommSemiring k] [Group G]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (e : σ₁.Equiv σ₂) (h : HasSolvableImage σ₁) : HasSolvableImage σ₂ :=
  have _ : Group.IsSolvable σ₁.toHomUnits.range := h
  Group.isSolvable_of_isSolvable_injective (f := (homUnitsRangeMulEquivOfEquiv e).symm.toMonoidHom)
    (homUnitsRangeMulEquivOfEquiv e).symm.injective

/-- **The Taylor--HSBT Two-Prime Family Congruence Bridge**. -/
theorem taylor_hsbt_two_prime_congruence_bridge
    {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [FiniteDimensional F Ω] [IsGalois F Ω]
    {F' L : IntermediateField F Ω} [Normal F F'] [IsGalois F L]
    [hSolv : Group.IsSolvable Gal(F'/F)] (hDisj : F'.LinearDisjoint L)
    {k₁ k₂ V₁ V₂ W₁ W₂ : Type u} [Field k₁] [Field k₂]
    [AddCommGroup V₁] [Module k₁ V₁] [AddCommGroup V₂] [Module k₂ V₂]
    [AddCommGroup W₁] [Module k₁ W₁] [AddCommGroup W₂] [Module k₂ W₂]
    (ρ₁ : Representation k₁ Gal(L/F) V₁) (ρ₂ : Representation k₂ Gal(L/F) V₂)
    (hIrr₁ : Representation.IsIrreducible ρ₁) (hIrr₂ : Representation.IsIrreducible ρ₂)
    (hSolv₂ : HasSolvableImage ρ₂) (hCop₂ : HasCoprimeImageOrder ρ₂)
    (r₁ : Representation k₁ Gal(Ω/F') W₁) (r₂ : Representation k₂ Gal(Ω/F') W₂)
    (e₁ : r₁.Equiv (restrictGalRep F' L ρ₁)) (e₂ : r₂.Equiv (restrictGalRep F' L ρ₂)) :
    Group.IsSolvable Gal(compositumExtension L F'/L) ∧
      Representation.IsIrreducible (restrictGalRep F' L ρ₁) ∧
      Representation.IsIrreducible r₁ ∧ Representation.IsIrreducible r₂ ∧
      Nonempty (r₁.toHomUnits.range ≃* ρ₁.toHomUnits.range) ∧
      Nonempty (r₂.toHomUnits.range ≃* ρ₂.toHomUnits.range) ∧
      HasSolvableImage r₂ ∧ HasCoprimeImageOrder r₂ := by
  have _ : Algebra.IsSeparable F F' := Algebra.isSeparable_tower_bot_of_isSeparable F F' Ω
  have _ : IsGalois F F' := {}
  have hSolvComp : Group.IsSolvable Gal(compositumExtension L F'/L) :=
    Group.isSolvable_of_isSolvable_injective
      (f := (compositumGalRestrictEquiv hDisj.symm).toMonoidHom)
      (compositumGalRestrictEquiv hDisj.symm).injective
  obtain ⟨hResIrr₁, hr₁Irr, hr₂Irr, -, -⟩ :=
    familyFiber_irreducibility_and_endomorphism_bridge hDisj ρ₁ ρ₂ hIrr₁ hIrr₂ r₁ r₂ e₁ e₂
  let π := IntermediateField.restrictRestrictAlgEquivMapHom F L F' Ω
  have hsurj : Function.Surjective π := ambientGalRestrictHom_surjective hDisj
  have hcomp₁ : restrictGalRep F' L ρ₁ = ρ₁.comp π := restrictGalRep_eq_comp F' L ρ₁
  have hcomp₂ : restrictGalRep F' L ρ₂ = ρ₂.comp π := restrictGalRep_eq_comp F' L ρ₂
  have eRes₁ : (restrictGalRep F' L ρ₁).toHomUnits.range ≃* ρ₁.toHomUnits.range :=
    hcomp₁ ▸ homUnitsRangeMulEquivOfSurjective hsurj ρ₁
  have eRes₂ : (restrictGalRep F' L ρ₂).toHomUnits.range ≃* ρ₂.toHomUnits.range :=
    hcomp₂ ▸ homUnitsRangeMulEquivOfSurjective hsurj ρ₂
  have hResSolv₂ : HasSolvableImage (restrictGalRep F' L ρ₂) := hcomp₂ ▸ hSolv₂.comp π
  have hResCop₂ : HasCoprimeImageOrder (restrictGalRep F' L ρ₂) := hcomp₂ ▸ hCop₂.comp π
  exact ⟨hSolvComp, hResIrr₁, hr₁Irr, hr₂Irr,
    ⟨(homUnitsRangeMulEquivOfEquiv e₁).trans eRes₁⟩,
    ⟨(homUnitsRangeMulEquivOfEquiv e₂).trans eRes₂⟩,
    hResSolv₂.of_equiv e₂.symm, hResCop₂.of_equiv e₂.symm⟩

end TaylorHSBTCongruenceBridge

/-! ### Concrete $S_3 \simeq D_3$ Witness over $\mathbb{F}_7$ and Sharpness Counterexample -/

section DihedralThreeMod7Witness

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over $\mathbb{F}_7$, the cyclotomic polynomial $X^2 + X + 1$ splits as $(X - 2)(X - 4)$. -/
theorem cyclotomic_three_splits_mod7 :
    ((X : (ZMod 7)[X]) - C 2) * (X - C 4) = X ^ 2 + X + 1 := by
  have h6 : (C (2 : ZMod 7) + C 4 : (ZMod 7)[X]) = -1 := by
    rw [← map_add, show (2 + 4 : ZMod 7) = -1 by decide, map_neg, map_one]
  have h8 : (C (2 : ZMod 7) * C 4 : (ZMod 7)[X]) = 1 := by
    rw [← map_mul, show (2 * 4 : ZMod 7) = 1 by decide, map_one]
  calc
    ((X : (ZMod 7)[X]) - C 2) * (X - C 4) = X ^ 2 - (C 2 + C 4) * X + C 2 * C 4 := by ring
    _ = X ^ 2 - (-1) * X + 1 := by rw [h6, h8]
    _ = X ^ 2 + X + 1 := by ring

/-- Order-$3$ map $\mathbb{Z}/3\mathbb{Z} \to \mathbb{F}_7$ sending $0 \mapsto 1$, $1 \mapsto 2$,
$2 \mapsto 4$. -/
def cubeRootMod7 (i : ZMod 3) : ZMod 7 :=
  match i.val with | 0 => 1 | 1 => 2 | _ => 4

@[simp]
theorem cubeRootMod7_zero : cubeRootMod7 0 = 1 := rfl

/-- Underlying $2 \times 2$ matrix over $\mathbb{F}_7$ for the faithful $D_3 \simeq S_3$
representation. -/
def s3Mod7Matrix : DihedralGroup 3 → Matrix (Fin 2) (Fin 2) (ZMod 7)
  | DihedralGroup.r i => Matrix.of fun a b : Fin 2 ↦
      if a = b then (if a = 0 then cubeRootMod7 (-i) else cubeRootMod7 i) else 0
  | DihedralGroup.sr i => Matrix.of fun a b : Fin 2 ↦
      if a = b then 0 else (if a = 0 then cubeRootMod7 i else cubeRootMod7 (-i))

/-- Every `s3Mod7Matrix g` has nonzero determinant in $\mathbb{F}_7$. -/
theorem s3Mod7Matrix_det_ne_zero : ∀ g : DihedralGroup 3, (s3Mod7Matrix g).det ≠ 0 := by decide

/-- `s3Mod7Matrix` maps the identity element of $D_3$ to the $2 \times 2$ identity matrix. -/
theorem s3Mod7Matrix_one : s3Mod7Matrix 1 = 1 :=
  Matrix.ext fun a b ↦ match a, b with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl

/-- `s3Mod7Matrix` is multiplicative on $D_3$. -/
theorem s3Mod7Matrix_mul (g h : DihedralGroup 3) :
    s3Mod7Matrix (g * h) = s3Mod7Matrix g * s3Mod7Matrix h := by
  ext a b
  fin_cases a
  · fin_cases b
    · revert g h
      decide
    · revert g h
      decide
  · fin_cases b
    · revert g h
      decide
    · revert g h
      decide

/-- Faithful $2$-dimensional residual representation $D_3 \to \mathrm{GL}_2(\mathbb{F}_7)$. -/
noncomputable def s3Mod7GLHom : DihedralGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) where
  toFun g := Matrix.GeneralLinearGroup.mkOfDetNeZero (s3Mod7Matrix g) (s3Mod7Matrix_det_ne_zero g)
  map_one' := Matrix.GeneralLinearGroup.ext (congrFun₂ s3Mod7Matrix_one)
  map_mul' g h := Matrix.GeneralLinearGroup.ext (congrFun₂ (s3Mod7Matrix_mul g h))

/-- Matrix coercion of `s3Mod7GLHom`. -/
theorem coe_s3Mod7GLHom (g : DihedralGroup 3) :
    (s3Mod7GLHom g : Matrix (Fin 2) (Fin 2) (ZMod 7)) = s3Mod7Matrix g := rfl

/-- Linear representation of $D_3 \simeq S_3$ on $\mathbb{F}_7^2$ attached to `s3Mod7GLHom`. -/
noncomputable def s3Mod7Rep : Representation (ZMod 7) (DihedralGroup 3) (Fin 2 → ZMod 7) :=
  matrixRepresentation s3Mod7GLHom

/-- Action formula for `s3Mod7Rep`. -/
theorem s3Mod7Rep_apply (g : DihedralGroup 3) (v : Fin 2 → ZMod 7) :
    s3Mod7Rep g v = Matrix.mulVec (s3Mod7Matrix g) v := rfl

/-- `s3Mod7GLHom` is injective on $D_3 \simeq S_3$. -/
theorem s3Mod7GLHom_injective : Function.Injective s3Mod7GLHom := fun g₁ g₂ h ↦ by
  have hm : s3Mod7Matrix g₁ = s3Mod7Matrix g₂ :=
    congrArg (fun u : Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) ↦
      (u : Matrix (Fin 2) (Fin 2) (ZMod 7))) h
  have h00 := congrFun (congrFun hm 0) 0
  have h01 := congrFun (congrFun hm 0) 1
  revert h00 h01
  decide +revert

private lemma natCard_dihedralThree : Nat.card (DihedralGroup 3) = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide

private lemma fin2_zmod7_decomp (u : Fin 2 → ZMod 7) :
    u = u 0 • (![1, 0] : Fin 2 → ZMod 7) + u 1 • (![0, 1] : Fin 2 → ZMod 7) := by
  ext i
  fin_cases i
  · simp
  · simp

/-- `s3Mod7GLHom` has exact $6$-element matrix image in $\mathrm{GL}_2(\mathbb{F}_7)$. -/
theorem card_range_s3Mod7GLHom : Nat.card s3Mod7GLHom.range = 6 := by
  have heqv : DihedralGroup 3 ≃ s3Mod7GLHom.range :=
    Equiv.ofBijective (fun g ↦ ⟨s3Mod7GLHom g, g, rfl⟩)
      ⟨fun _ _ h ↦ s3Mod7GLHom_injective (congrArg Subtype.val h), fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩⟩
  rw [← Nat.card_congr heqv]
  exact natCard_dihedralThree

/-- **Irreducibility of `s3Mod7Rep` on $D_3 \simeq S_3$ over $\mathbb{F}_7$**. -/
theorem s3Mod7Rep_isIrreducible : Representation.IsIrreducible s3Mod7Rep := by
  refine ⟨fun W ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top,
      Submodule.eq_top_iff']
    have hne : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hbot (Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr hall))
    rcases hne with ⟨v, hvW, hv0⟩
    have hv_c : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hb
      push Not at hb
      exact hv0 (funext fun i ↦ match i with | 0 => hb.1 | 1 => hb.2)
    have hspan_of_v0 : ∀ w : Fin 2 → ZMod 7, w ∈ W.toSubmodule → w 0 ≠ 0 →
        (![1, 0] : Fin 2 → ZMod 7) ∈ W.toSubmodule ∧
          (![0, 1] : Fin 2 → ZMod 7) ∈ W.toSubmodule := fun w hw hw0 ↦ by
      let proj : Fin 2 → ZMod 7 := s3Mod7Rep (DihedralGroup.r 1) w - (2 : ZMod 7) • w
      have hproj_mem : proj ∈ W.toSubmodule := sub_mem
        (W.apply_mem_toSubmodule (DihedralGroup.r 1) hw) (Submodule.smul_mem W.toSubmodule 2 hw)
      have hr1 : cubeRootMod7 (-1) = 4 := rfl
      have hr2 : cubeRootMod7 1 = 2 := rfl
      have hproj_eq : proj = (2 * w 0) • (![1, 0] : Fin 2 → ZMod 7) := by
        ext i
        simp only [proj, Pi.sub_apply, Pi.smul_apply, s3Mod7Rep_apply, smul_eq_mul]
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, s3Mod7Matrix, hr1]
          ring
        · simp [Matrix.mulVec, dotProduct, s3Mod7Matrix, hr2]
      have h2w0 : (2 : ZMod 7) * w 0 ≠ 0 := mul_ne_zero (by decide) hw0
      have he0 : (![1, 0] : Fin 2 → ZMod 7) ∈ W.toSubmodule := by
        have hsm := Submodule.smul_mem W.toSubmodule (2 * w 0)⁻¹ hproj_mem
        rwa [hproj_eq, smul_smul, inv_mul_cancel₀ h2w0, one_smul] at hsm
      have hsr_eq : s3Mod7Rep (DihedralGroup.sr 0) (![1, 0] : Fin 2 → ZMod 7) = ![0, 1] :=
        funext fun i ↦ by
          fin_cases i
          · simp [s3Mod7Rep_apply, Matrix.mulVec, dotProduct, s3Mod7Matrix]
          · simp [s3Mod7Rep_apply, Matrix.mulVec, dotProduct, s3Mod7Matrix]
      exact ⟨he0, hsr_eq ▸ W.apply_mem_toSubmodule (DihedralGroup.sr 0) he0⟩
    have hbasis : (![1, 0] : Fin 2 → ZMod 7) ∈ W.toSubmodule ∧
        (![0, 1] : Fin 2 → ZMod 7) ∈ W.toSubmodule :=
      hv_c.elim (hspan_of_v0 v hvW) fun hv1_ne ↦
        have hw0 : (s3Mod7Rep (DihedralGroup.sr 0) v) 0 = v 1 := by
          simp [s3Mod7Rep_apply, Matrix.mulVec, dotProduct, s3Mod7Matrix]
        hspan_of_v0 _ (W.apply_mem_toSubmodule (DihedralGroup.sr 0) hvW) (hw0 ▸ hv1_ne)
    intro u
    rw [fin2_zmod7_decomp u]
    exact add_mem (Submodule.smul_mem _ _ hbasis.1) (Submodule.smul_mem _ _ hbasis.2)

/-- **Linearly Disjoint $C_2 \times S_3$ Base-Change Witness**. -/
theorem s3Mod7ProductDisjoint_preserves_image_and_irreducibility :
    let G := Multiplicative (ZMod 2) × DihedralGroup 3
    let ρG : G →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 7) :=
      s3Mod7GLHom.comp (MonoidHom.snd (Multiplicative (ZMod 2)) (DihedralGroup 3))
    let Hdisj : Subgroup G := (MonoidHom.fst (Multiplicative (ZMod 2)) (DihedralGroup 3)).ker
    Nat.card (ρG.comp Hdisj.subtype).range = 6 ∧
      Representation.IsIrreducible (matrixRepresentation (ρG.comp Hdisj.subtype)) := by
  intro G ρG Hdisj
  let π : Hdisj →* DihedralGroup 3 :=
    (MonoidHom.snd (Multiplicative (ZMod 2)) (DihedralGroup 3)).comp Hdisj.subtype
  have hπ_surj : Function.Surjective π := fun g ↦ ⟨⟨(1, g), rfl⟩, rfl⟩
  change Nat.card (s3Mod7GLHom.comp π).range = 6 ∧
    Representation.IsIrreducible (matrixRepresentation (s3Mod7GLHom.comp π))
  rw [monoidHom_range_comp_of_surjective s3Mod7GLHom hπ_surj]
  exact ⟨card_range_s3Mod7GLHom,
    (π.isIrreducible_comp_surjective_iff hπ_surj s3Mod7Rep).mpr s3Mod7Rep_isIrreducible⟩

/-- Determinant sign character $D_3 \to \mathbb{F}_7^\times$. -/
noncomputable def s3SignUnitsHom : DihedralGroup 3 →* (ZMod 7)ˣ := detCharacter s3Mod7GLHom

/-- Index-$2$ normal rotation subgroup $A_3 \simeq C_3 = \{r_0, r_1, r_2\} \trianglelefteq D_3$. -/
noncomputable def dihedralThreeRotations : Subgroup (DihedralGroup 3) := s3SignUnitsHom.ker

private lemma det_s3Mod7Matrix_eq_one_iff :
    ∀ g : DihedralGroup 3, (s3Mod7Matrix g).det = 1 ↔ ∃ i : ZMod 3, g = DihedralGroup.r i := by
  decide

private theorem mem_dihedralThreeRotations_iff (g : DihedralGroup 3) :
    g ∈ dihedralThreeRotations ↔ ∃ i : ZMod 3, g = DihedralGroup.r i := by
  simpa only [dihedralThreeRotations, MonoidHom.mem_ker, s3SignUnitsHom, detCharacter,
    MonoidHom.comp_apply, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply,
    coe_s3Mod7GLHom, Units.val_one] using det_s3Mod7Matrix_eq_one_iff g

/-- `dihedralThreeRotations` has order $3$ and index $2$ in `DihedralGroup 3`. -/
theorem dihedralThreeRotations_index :
    Nat.card dihedralThreeRotations = 3 ∧ dihedralThreeRotations.index = 2 := by
  have hcard : Nat.card dihedralThreeRotations = 3 := by
    let heqv : ZMod 3 ≃ dihedralThreeRotations :=
      { toFun := fun i ↦ ⟨DihedralGroup.r i, (mem_dihedralThreeRotations_iff _).mpr ⟨i, rfl⟩⟩
        invFun := fun g ↦ match g.1 with | DihedralGroup.r i => i | DihedralGroup.sr i => i
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨g, hg⟩ ↦ by
          obtain ⟨i, rfl⟩ := (mem_dihedralThreeRotations_iff g).mp hg
          rfl }
    rw [← Nat.card_congr heqv, Nat.card_zmod]
  refine ⟨hcard, ?_⟩
  have hmul := dihedralThreeRotations.index_mul_card
  rw [hcard, natCard_dihedralThree] at hmul
  omega

/-- First $1$-dimensional eigen-subrepresentation $\mathbb{F}_7 e_0$ of `s3Mod7Rep|_{A_3}`. -/
noncomputable def rotEigenSubrepFour :
    Subrepresentation (s3Mod7Rep.comp dihedralThreeRotations.subtype) where
  toSubmodule := Submodule.span (ZMod 7) {![1, 0]}
  apply_mem_toSubmodule := by
    rintro ⟨i | i, hg⟩ v hv
    · rw [Submodule.mem_span_singleton] at hv ⊢
      rcases hv with ⟨c, rfl⟩
      refine ⟨c * cubeRootMod7 (-i), funext fun a ↦ ?_⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, s3Mod7Rep_apply, Pi.smul_apply,
        smul_eq_mul]
      fin_cases a
      · simp [Matrix.mulVec, dotProduct, s3Mod7Matrix, mul_comm]
      · simp [Matrix.mulVec, dotProduct, s3Mod7Matrix]
    · rcases (mem_dihedralThreeRotations_iff _).mp hg with ⟨_, h⟩
      cases h

/-- Second $1$-dimensional eigen-subrepresentation $\mathbb{F}_7 e_1$ of `s3Mod7Rep|_{A_3}`. -/
noncomputable def rotEigenSubrepTwo :
    Subrepresentation (s3Mod7Rep.comp dihedralThreeRotations.subtype) where
  toSubmodule := Submodule.span (ZMod 7) {![0, 1]}
  apply_mem_toSubmodule := by
    rintro ⟨i | i, hg⟩ v hv
    · rw [Submodule.mem_span_singleton] at hv ⊢
      rcases hv with ⟨c, rfl⟩
      refine ⟨c * cubeRootMod7 i, funext fun a ↦ ?_⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, s3Mod7Rep_apply, Pi.smul_apply,
        smul_eq_mul]
      fin_cases a
      · simp [Matrix.mulVec, dotProduct, s3Mod7Matrix]
      · simp [Matrix.mulVec, dotProduct, s3Mod7Matrix, mul_comm]
    · rcases (mem_dihedralThreeRotations_iff _).mp hg with ⟨_, h⟩
      cases h

/-- `rotEigenSubrepFour` and `rotEigenSubrepTwo` are proper, nonzero, complementary
subrepresentations of `s3Mod7Rep` restricted to $A_3 \simeq C_3$. -/
theorem isCompl_rotEigenSubreps :
    rotEigenSubrepFour ≠ ⊥ ∧ rotEigenSubrepFour ≠ ⊤ ∧
      IsCompl rotEigenSubrepFour rotEigenSubrepTwo := by
  have hne_bot : rotEigenSubrepFour ≠ ⊥ := fun hbot ↦ by
    have hmem : (![1, 0] : Fin 2 → ZMod 7) ∈ rotEigenSubrepFour.toSubmodule :=
      Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    norm_num at h0
  have hne_top : rotEigenSubrepFour ≠ ⊤ := fun htop ↦ by
    have hmem : (![0, 1] : Fin 2 → ZMod 7) ∈
        (⊤ : Subrepresentation (s3Mod7Rep.comp dihedralThreeRotations.subtype)).toSubmodule :=
      Submodule.mem_top
    rw [← htop] at hmem
    change (![0, 1] : Fin 2 → ZMod 7) ∈ Submodule.span (ZMod 7) {![1, 0]} at hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hc1 := congrFun hc 1
    simp at hc1
  refine ⟨hne_bot, hne_top, ?_⟩
  rw [← Subrepresentation.isCompl_toSubmodule, isCompl_iff, disjoint_iff, codisjoint_iff,
    Submodule.eq_bot_iff, Submodule.eq_top_iff']
  refine ⟨fun v ⟨hv4, hv2⟩ ↦ ?_, fun v ↦ ?_⟩
  · change v ∈ Submodule.span (ZMod 7) {![1, 0]} at hv4
    change v ∈ Submodule.span (ZMod 7) {![0, 1]} at hv2
    rcases Submodule.mem_span_singleton.mp hv4 with ⟨c, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv2 with ⟨_, hd⟩
    have hc0 : c = 0 := by simpa using (congrFun hd 0).symm
    exact funext fun i ↦ match i with | 0 => by simp [hc0] | 1 => by simp [hc0]
  · rw [fin2_zmod7_decomp v]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

/-- Explicit direct-sum splitting of `s3Mod7Rep|_{A_3}` over $\mathbb{F}_7$. -/
noncomputable def s3Mod7RepRestrictRotationsEquivProd :
    Representation.Equiv (s3Mod7Rep.comp dihedralThreeRotations.subtype)
      (rotEigenSubrepFour.toRepresentation.prod rotEigenSubrepTwo.toRepresentation) :=
  Subrepresentation.equivProdOfIsCompl isCompl_rotEigenSubreps.2.2

/-- **Linear-Disjointness Sharpness Counterexample**: although `s3Mod7Rep` is irreducible on
$D_3 \simeq S_3$ over $\mathbb{F}_7$, restricting to the non-disjoint index-$2$ subgroup
`dihedralThreeRotations` ($A_3 \simeq C_3$) drops the matrix image to order $3$ and destroys
irreducibility over $\mathbb{F}_7$. -/
theorem not_isIrreducible_s3Mod7Rep_restrict_rotations :
    Representation.IsIrreducible s3Mod7Rep ∧
      Nat.card (s3Mod7GLHom.comp dihedralThreeRotations.subtype).range = 3 ∧
      ¬ Representation.IsIrreducible (s3Mod7Rep.comp dihedralThreeRotations.subtype) := by
  refine ⟨s3Mod7Rep_isIrreducible, ?_, fun hIrr ↦ ?_⟩
  · have hinj : Function.Injective (s3Mod7GLHom.comp dihedralThreeRotations.subtype) :=
      s3Mod7GLHom_injective.comp dihedralThreeRotations.subtype_injective
    have heqv : dihedralThreeRotations ≃
        (s3Mod7GLHom.comp dihedralThreeRotations.subtype).range :=
      Equiv.ofBijective (fun g ↦ ⟨(s3Mod7GLHom.comp dihedralThreeRotations.subtype) g, g, rfl⟩)
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩⟩
    rw [← Nat.card_congr heqv]
    exact dihedralThreeRotations_index.1
  · obtain ⟨hne_bot, hne_top, -⟩ := isCompl_rotEigenSubreps
    rcases hIrr.eq_bot_or_eq_top rotEigenSubrepFour with hbot | htop
    · exact hne_bot hbot
    · exact hne_top htop

/-- Concrete producer: `s3Mod7Rep` on $D_3 \simeq S_3$ has both solvable operator image and
coprime-to-$7$ image order $6$. -/
theorem s3Mod7Rep_hasSolvableImage_and_coprimeOrder :
    HasSolvableImage s3Mod7Rep ∧ HasCoprimeImageOrder s3Mod7Rep := by
  have hRotAb : ∀ a b : dihedralThreeRotations, a * b = b * a := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    obtain ⟨i, rfl⟩ := (mem_dihedralThreeRotations_iff a).mp ha
    obtain ⟨j, rfl⟩ := (mem_dihedralThreeRotations_iff b).mp hb
    exact Subtype.ext (by simp [add_comm])
  let _ : CommGroup dihedralThreeRotations :=
    { (inferInstance : Group dihedralThreeRotations) with mul_comm := hRotAb }
  have _ : Group.IsSolvable (DihedralGroup 3) :=
    Group.isSolvable_of_ker_le_range dihedralThreeRotations.subtype s3SignUnitsHom
      (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
  have hSolv : HasSolvableImage s3Mod7Rep :=
    Group.isSolvable_of_surjective s3Mod7Rep.toHomUnits.rangeRestrict_surjective
  have hinj : Function.Injective s3Mod7Rep := fun g₁ g₂ h ↦ s3Mod7GLHom_injective <|
    Matrix.GeneralLinearGroup.ext fun a b ↦ by
      have colEq := congrArg (fun f : (Fin 2 → ZMod 7) →ₗ[ZMod 7] (Fin 2 → ZMod 7) ↦
        f (Pi.single b 1) a) h
      simpa [coe_s3Mod7GLHom, s3Mod7Rep_apply, Matrix.mulVec_single_one] using colEq
  have heqv : DihedralGroup 3 ≃ Set.range s3Mod7Rep := Equiv.ofInjective s3Mod7Rep hinj
  refine ⟨hSolv, Set.finite_range s3Mod7Rep, ?_⟩
  rw [← Nat.card_congr heqv, natCard_dihedralThree]
  decide

/-- Second concrete producer: restricting `s3Mod7Rep` to $A_3 \simeq C_3$ preserves
`HasSolvableImage` and `HasCoprimeImageOrder`. -/
theorem s3Mod7Rep_rotations_hasSolvableImage_and_coprimeOrder :
    HasSolvableImage (s3Mod7Rep.comp dihedralThreeRotations.subtype) ∧
      HasCoprimeImageOrder (s3Mod7Rep.comp dihedralThreeRotations.subtype) :=
  ⟨s3Mod7Rep_hasSolvableImage_and_coprimeOrder.1.comp dihedralThreeRotations.subtype,
    s3Mod7Rep_hasSolvableImage_and_coprimeOrder.2.comp dihedralThreeRotations.subtype⟩

end DihedralThreeMod7Witness

end NumberTheory.GaloisRepresentations.PotentialAutomorphy
