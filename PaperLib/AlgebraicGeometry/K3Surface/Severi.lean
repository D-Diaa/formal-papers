module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Reflection

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Reflection

/-!
# Polarized Néron–Severi Lattices, Hodge Index Inequalities, Nodal Reflections, and Severi Theory

On a projective K3 surface $X$, the Néron–Severi lattice $\mathrm{NS}(X) \cong \mathrm{Pic}(X)$
carries a symmetric bilinear intersection pairing $B$ of hyperbolic signature $(1, \rho(X) - 1)$, a
degree-$2d$ polarization class $h$ with $B(h, h) = 2 d > 0$, nodal $(-2)$-roots $\delta$
representing smooth rational curves, and trivial canonical class $K_X = 0$.

Working over commutative semirings, commutative rings, strictly ordered commutative domains, fields,
and $\mathbb{Z}$ on canonical `LinearMap.BilinForm` carriers, this module develops:

1. **Polarization classes, primitive submodules, and scaled projections**: degree-$2d$
   polarizations (`LinearMap.BilinForm.IsPolarizationClass`), primitive orthogonal complements
   $h^\perp = \ker(B(h, \cdot))$ (`LinearMap.BilinForm.primitiveSubmodule`), orthogonal direct-sum
   splittings (`LinearMap.BilinForm.isCompl_span_primitiveSubmodule_of_isUnit`,
   `LinearMap.BilinForm.isCompl_span_primitiveSubmodule`), and the scaled projection
   $\pi_h(x) = B(h, h) x - B(h, x) h$ (`LinearMap.BilinForm.primitiveProjection`) with its bilinear
   and quadratic norm identities (`LinearMap.BilinForm.pairing_primitiveProjection_eq`,
   `LinearMap.BilinForm.norm_primitiveProjection_eq`).
2. **The algebraic Hodge Index Theorem and positive-cone positivity**: the Hodge index condition
   (`LinearMap.BilinForm.HasHodgeIndexAt`), the inequality $B(h, h) B(x, x) \le B(h, x)^2$
   (`LinearMap.BilinForm.HasHodgeIndexAt.mul_le_sq`), the equality criteria $\pi_h(x) = 0 \iff
   B(h, h) x = B(h, x) h$ (`LinearMap.BilinForm.HasHodgeIndexAt.mul_eq_sq_iff`,
   `LinearMap.BilinForm.HasHodgeIndexAt.mul_eq_sq_iff_smul_eq`), and positive-cone pairing
   positivity $B(x, y) > 0$ (`LinearMap.BilinForm.HasHodgeIndexAt.pairing_pos_of_pos_cone`).
3. **Nodal $(-2)$-roots, Picard–Lefschetz reflections, and the K3 Weyl chamber**: nodal roots
   (`LinearMap.BilinForm.IsNodalRoot`), the Picard–Lefschetz reflection automorphism
   $s_\delta(x) = x + B(x, \delta) \delta$ (`LinearMap.BilinForm.nodalReflection`), involutivity,
   isometry (`LinearMap.BilinForm.map_nodalReflection`), determinant $-1$
   (`LinearMap.BilinForm.det_nodalReflection`), wall-crossing sign reversal, and convexity of
   `LinearMap.BilinForm.posCone` and `LinearMap.BilinForm.weylChamber`.
4. **K3 arithmetic genus, Severi's nodal genus formula, and rank-$2$ models**: K3 arithmetic genus
   $p_a(D) = 1 + \lfloor B(D, D) / 2 \rfloor$ (`LinearMap.BilinForm.k3ArithmeticGenus`), adjunction
   $2 p_a(D) - 2 = B(D, D)$, additivity (`LinearMap.BilinForm.k3ArithmeticGenus_add`), Severi's
   nodal geometric genus (`LinearMap.BilinForm.severiGeometricGenus`), node bounds,
   rationality criterion, strict-transform self-intersection
   (`LinearMap.BilinForm.strictTransform_selfIntersection`), and the rank-$2$ hyperbolic models
   `LinearMap.BilinForm.polarizedRankTwoForm` on $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations

* `LinearMap.BilinForm.IsPolarizationClass`, `LinearMap.BilinForm.primitiveSubmodule`,
  `LinearMap.BilinForm.primitiveProjection`, `LinearMap.BilinForm.norm_primitiveProjection_eq`,
  `LinearMap.BilinForm.isCompl_span_primitiveSubmodule`.
* `LinearMap.BilinForm.HasHodgeIndexAt`, `LinearMap.BilinForm.HasHodgeIndexAt.mul_le_sq`,
  `LinearMap.BilinForm.HasHodgeIndexAt.mul_eq_sq_iff`,
  `LinearMap.BilinForm.HasHodgeIndexAt.mul_eq_sq_iff_smul_eq`,
  `LinearMap.BilinForm.HasHodgeIndexAt.ne_zero_of_pos_norm`,
  `LinearMap.BilinForm.HasHodgeIndexAt.eq_zero_of_nonneg_of_ortho`,
  `LinearMap.BilinForm.HasHodgeIndexAt.pairing_pos_of_pos_cone`.
* `LinearMap.BilinForm.IsNodalRoot`, `LinearMap.BilinForm.nodalReflection`,
  `LinearMap.BilinForm.map_nodalReflection`, `LinearMap.BilinForm.det_nodalReflection`,
  `LinearMap.BilinForm.posCone`, `LinearMap.BilinForm.weylChamber`,
  `LinearMap.BilinForm.smul_mem_weylChamber`, `LinearMap.BilinForm.add_mem_weylChamber`.
* `LinearMap.BilinForm.k3ArithmeticGenus`, `LinearMap.BilinForm.two_mul_k3ArithmeticGenus_sub_two`,
  `LinearMap.BilinForm.k3ArithmeticGenus_add`,
  `LinearMap.BilinForm.k3ArithmeticGenus_nodalReflection`,
  `LinearMap.BilinForm.severiGeometricGenus`, `LinearMap.BilinForm.severiGeometricGenus_nonneg_iff`,
  `LinearMap.BilinForm.severiGeometricGenus_eq_zero_iff`,
  `LinearMap.BilinForm.strictTransform_selfIntersection`.
* `LinearMap.BilinForm.polarizedRankTwoForm`,
  `LinearMap.BilinForm.isPolarizationClass_polarizedRankTwoForm`,
  `LinearMap.BilinForm.hasHodgeIndexAt_polarizedRankTwoForm`,
  `LinearMap.BilinForm.isNodalRoot_polarizedRankTwoForm_snd`,
  `LinearMap.BilinForm.not_isNodalRoot_polarizedRankTwoForm_fst`,
  `LinearMap.BilinForm.not_hasHodgeIndexAt_polarizedRankTwoForm_snd`.
-/

public section

namespace LinearMap.BilinForm

/-! ### Polarization classes, primitive orthogonal submodules, and scaled projections -/

section PolarizationSemiring
variable {R N : Type*} [CommSemiring R] [PartialOrder R] [AddCommMonoid N] [Module R N]
/-- An element `h : N` is a **degree-`2d` polarization class** for a bilinear form `B` over a
partially ordered commutative semiring `R` if `0 < d` and `B h h = 2 * d`. -/
def IsPolarizationClass (B : LinearMap.BilinForm R N) (h : N) (d : R) : Prop :=
  0 < d ∧ B h h = 2 * d

/-- Definitional unfolding of `LinearMap.BilinForm.IsPolarizationClass`. -/
theorem isPolarizationClass_def (B : LinearMap.BilinForm R N) (h : N) (d : R) :
    B.IsPolarizationClass h d = (0 < d ∧ B h h = 2 * d) := by rfl

@[simp, grind =] theorem isPolarizationClass_iff {B : LinearMap.BilinForm R N} {h : N} {d : R} :
    B.IsPolarizationClass h d ↔ 0 < d ∧ B h h = 2 * d := Iff.rfl

/-- The half-degree parameter `d` of a polarization class is strictly positive. -/
theorem IsPolarizationClass.pos {B : LinearMap.BilinForm R N} {h : N} {d : R}
    (hp : B.IsPolarizationClass h d) : 0 < d := hp.1

/-- The self-pairing of a degree-`2d` polarization class equals `2 * d`. -/
theorem IsPolarizationClass.apply_self {B : LinearMap.BilinForm R N} {h : N} {d : R}
    (hp : B.IsPolarizationClass h d) : B h h = 2 * d := hp.2

/-- Transfer of degree-`2d` polarization classes across linear equivalences. -/
theorem isPolarizationClass_congr {N' : Type*} [AddCommMonoid N'] [Module R N']
    (e : N ≃ₗ[R] N') (B : LinearMap.BilinForm R N) (h : N) (d : R) :
    (B.congr e).IsPolarizationClass (e h) d ↔ B.IsPolarizationClass h d := by
  simp [isPolarizationClass_iff]
end PolarizationSemiring
section PolarizationRing
variable {R N : Type*} [CommRing R] [PartialOrder R] [AddCommGroup N] [Module R N]
/-- Negating a degree-`2d` polarization class preserves its degree-`2d` polarization property. -/
theorem IsPolarizationClass.neg {B : LinearMap.BilinForm R N} {h : N} {d : R}
    (hp : B.IsPolarizationClass h d) : B.IsPolarizationClass (-h) d :=
  ⟨hp.pos, by simpa using hp.apply_self⟩
end PolarizationRing
section PolarizationOrderedRing
variable {R N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup N] [Module R N]

/-- Over a strictly ordered commutative ring, every polarization class has `0 < B h h`. -/
theorem IsPolarizationClass.self_pos {B : LinearMap.BilinForm R N} {h : N} {d : R}
    (hp : B.IsPolarizationClass h d) : 0 < B h h := by
  rw [hp.apply_self]
  exact mul_pos two_pos hp.pos

/-- A polarization class over a strictly ordered commutative ring is nonzero. -/
theorem IsPolarizationClass.ne_zero {B : LinearMap.BilinForm R N} {h : N} {d : R}
    (hp : B.IsPolarizationClass h d) : h ≠ 0 := by
  rintro rfl
  have hpos := hp.self_pos
  simp at hpos

/-- The zero vector is never a polarization class over a strictly ordered ring. -/
theorem not_isPolarizationClass_zero (B : LinearMap.BilinForm R N) (d : R) :
    ¬ B.IsPolarizationClass 0 d := fun hp ↦ hp.ne_zero rfl
end PolarizationOrderedRing
section PrimitiveSubmodule
variable {R N : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]
/-- The **primitive orthogonal submodule** $h^\perp := \ker(B(h, \cdot)) = \{x \in N \mid
B(h, x) = 0\}$ orthogonal to `h : N` with respect to `B`. -/
def primitiveSubmodule (B : LinearMap.BilinForm R N) (h : N) : Submodule R N :=
  LinearMap.ker (B h)

/-- Definitional unfolding of `LinearMap.BilinForm.primitiveSubmodule`. -/
theorem primitiveSubmodule_def (B : LinearMap.BilinForm R N) (h : N) :
    B.primitiveSubmodule h = LinearMap.ker (B h) := by rfl

@[simp, grind =] theorem mem_primitiveSubmodule_iff {B : LinearMap.BilinForm R N} {h x : N} :
    x ∈ B.primitiveSubmodule h ↔ B h x = 0 := Iff.rfl

@[simp] theorem primitiveSubmodule_zero (B : LinearMap.BilinForm R N) :
    B.primitiveSubmodule 0 = ⊤ := by ext x; simp

/-- `B.primitiveSubmodule h` coincides with the orthogonal complement `B.orthogonal (R ∙ h)`. -/
theorem primitiveSubmodule_eq_orthogonal_span (B : LinearMap.BilinForm R N) (h : N) :
    B.primitiveSubmodule h = B.orthogonal (Submodule.span R {h}) := by
  ext x
  rw [mem_primitiveSubmodule_iff, mem_orthogonal_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx ↦ hx h (Submodule.mem_span_singleton_self h)⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp [hx]

/-- For symmetric `B`, orthogonality to `h` is symmetric in the two vectors. -/
theorem IsSymm.mem_primitiveSubmodule_comm {B : LinearMap.BilinForm R N} (hB : B.IsSymm)
    {h x : N} : x ∈ B.primitiveSubmodule h ↔ h ∈ B.primitiveSubmodule x := by
  rw [mem_primitiveSubmodule_iff, mem_primitiveSubmodule_iff, hB.eq]
end PrimitiveSubmodule
section PrimitiveSplitting
/-- Over any commutative ring `R`, if `B h h` is a unit then `R ∙ h` and `B.primitiveSubmodule h`
are complementary submodules of `N`. -/
theorem isCompl_span_primitiveSubmodule_of_isUnit {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] {B : LinearMap.BilinForm R N} {h : N} (hh : IsUnit (B h h)) :
    IsCompl (Submodule.span R {h}) (B.primitiveSubmodule h) := by
  rw [B.primitiveSubmodule_eq_orthogonal_span]
  exact B.isCompl_span_singleton_orthogonal_of_isUnit h hh

/-- Over a field `K`, whenever `B h h ≠ 0`, the line `K ∙ h` and the primitive subspace
`B.primitiveSubmodule h` are complementary subspaces: `N = (K ∙ h) ⊕ h^\perp`. -/
theorem isCompl_span_primitiveSubmodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} {h : V} (hh : B h h ≠ 0) :
    IsCompl (Submodule.span K {h}) (B.primitiveSubmodule h) := by
  rw [B.primitiveSubmodule_eq_orthogonal_span]
  exact B.isCompl_span_singleton_orthogonal hh
end PrimitiveSplitting
section PrimitiveProjection
variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
/-- The **scaled primitive projection** $\pi_h \colon N \to N$ sending
$x \mapsto B(h, h) \cdot x - B(h, x) \cdot h$, projecting onto $h^\perp$ without denominators. -/
def primitiveProjection (B : LinearMap.BilinForm R N) (h : N) : N →ₗ[R] N :=
  B h h • LinearMap.id - (B h).smulRight h

/-- Definitional unfolding of `LinearMap.BilinForm.primitiveProjection`. -/
theorem primitiveProjection_def (B : LinearMap.BilinForm R N) (h : N) :
    B.primitiveProjection h = B h h • LinearMap.id - (B h).smulRight h := by rfl

@[simp, grind =] theorem primitiveProjection_apply (B : LinearMap.BilinForm R N) (h x : N) :
    B.primitiveProjection h x = B h h • x - B h x • h := by rfl

@[simp] theorem primitiveProjection_zero_left (B : LinearMap.BilinForm R N) :
    B.primitiveProjection 0 = 0 := by ext x; simp

/-- Every value $\pi_h(x)$ of the scaled primitive projection lies in $h^\perp$. -/
theorem primitiveProjection_mem_primitiveSubmodule (B : LinearMap.BilinForm R N) (h x : N) :
    B.primitiveProjection h x ∈ B.primitiveSubmodule h := by
  rw [mem_primitiveSubmodule_iff, primitiveProjection_apply, map_sub, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- Pairing `h` on the left against any scaled primitive projection value vanishes. -/
theorem apply_primitiveProjection_right (B : LinearMap.BilinForm R N) (h x : N) :
    B h (B.primitiveProjection h x) = 0 :=
  B.primitiveProjection_mem_primitiveSubmodule h x

/-- The scaled primitive projection annihilates `h` itself: $\pi_h(h) = 0$. -/
theorem primitiveProjection_self (B : LinearMap.BilinForm R N) (h : N) :
    B.primitiveProjection h h = 0 := by rw [primitiveProjection_apply, sub_self]

/-- The scaled primitive projection annihilates every scalar multiple of `h`. -/
theorem primitiveProjection_smul_self (B : LinearMap.BilinForm R N) (h : N) (c : R) :
    B.primitiveProjection h (c • h) = 0 := by rw [map_smul, primitiveProjection_self, smul_zero]

/-- On the primitive submodule $h^\perp$, $\pi_h$ acts as scalar multiplication by $B(h, h)$. -/
theorem primitiveProjection_eq_smul_of_mem (B : LinearMap.BilinForm R N) {h v : N}
    (hv : v ∈ B.primitiveSubmodule h) : B.primitiveProjection h v = B h h • v := by
  rw [primitiveProjection_apply, mem_primitiveSubmodule_iff.mp hv, zero_smul, sub_zero]

/-- Scaled idempotence of $\pi_h$: $\pi_h \circ \pi_h = B(h, h) \cdot \pi_h$. -/
theorem primitiveProjection_comp_self (B : LinearMap.BilinForm R N) (h : N) :
    (B.primitiveProjection h).comp (B.primitiveProjection h) = B h h • B.primitiveProjection h := by
  ext x
  exact B.primitiveProjection_eq_smul_of_mem (B.primitiveProjection_mem_primitiveSubmodule h x)

/-- Characterization of $\ker(\pi_h)$: $\pi_h(x) = 0 \iff B(h, h) \cdot x = B(h, x) \cdot h$. -/
theorem primitiveProjection_eq_zero_iff (B : LinearMap.BilinForm R N) (h x : N) :
    B.primitiveProjection h x = 0 ↔ B h h • x = B h x • h := by
  rw [primitiveProjection_apply, sub_eq_zero]

/-- **Polarized bilinear identity for $\pi_h$.** For symmetric `B`,
$B(\pi_h(x), \pi_h(y)) = B(h, h) \bigl(B(h, h) B(x, y) - B(h, x) B(h, y)\bigr)$. -/
theorem pairing_primitiveProjection_eq (B : LinearMap.BilinForm R N) (hB : B.IsSymm)
    (h x y : N) :
    B (B.primitiveProjection h x) (B.primitiveProjection h y) =
      B h h * (B h h * B x y - B h x * B h y) := by
  simp only [primitiveProjection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hB.eq x h]
  ring

/-- **Exact quadratic norm identity for $\pi_h$.** For symmetric `B`,
$B(\pi_h(x), \pi_h(x)) = B(h, h) \bigl(B(h, h) B(x, x) - B(h, x)^2\bigr)$. -/
theorem norm_primitiveProjection_eq (B : LinearMap.BilinForm R N) (hB : B.IsSymm) (h x : N) :
    B (B.primitiveProjection h x) (B.primitiveProjection h x) =
      B h h * (B h h * B x x - B h x ^ 2) := by
  rw [B.pairing_primitiveProjection_eq hB h x x, sq]
end PrimitiveProjection

/-! ### The Hodge index condition and the algebraic Hodge Index Theorem -/

section HasHodgeIndexDef
variable {R N : Type*} [CommSemiring R] [PartialOrder R] [AddCommMonoid N] [Module R N]
/-- A bilinear form `B` **satisfies the Hodge index condition at `h`** if `0 < B h h` and `B` is
negative definite on $h^\perp$: every $v \in h^\perp$ satisfies $B(v, v) \le 0$ and
$B(v, v) = 0 \implies v = 0$. -/
def HasHodgeIndexAt (B : LinearMap.BilinForm R N) (h : N) : Prop :=
  0 < B h h ∧ ∀ v ∈ B.primitiveSubmodule h, B v v ≤ 0 ∧ (B v v = 0 → v = 0)

/-- Definitional unfolding of `LinearMap.BilinForm.HasHodgeIndexAt`. -/
theorem hasHodgeIndexAt_def (B : LinearMap.BilinForm R N) (h : N) :
    B.HasHodgeIndexAt h =
      (0 < B h h ∧ ∀ v ∈ B.primitiveSubmodule h, B v v ≤ 0 ∧ (B v v = 0 → v = 0)) := by rfl

@[simp, grind =] theorem hasHodgeIndexAt_iff {B : LinearMap.BilinForm R N} {h : N} :
    B.HasHodgeIndexAt h ↔
      0 < B h h ∧ ∀ v ∈ B.primitiveSubmodule h, B v v ≤ 0 ∧ (B v v = 0 → v = 0) := Iff.rfl

/-- The zero vector never satisfies the Hodge index condition. -/
theorem not_hasHodgeIndexAt_zero (B : LinearMap.BilinForm R N) :
    ¬ B.HasHodgeIndexAt 0 := by simp [hasHodgeIndexAt_iff]

/-- The self-pairing `B h h` is strictly positive whenever `B.HasHodgeIndexAt h` holds. -/
theorem HasHodgeIndexAt.self_pos {B : LinearMap.BilinForm R N} {h : N}
    (hH : B.HasHodgeIndexAt h) : 0 < B h h := hH.1

/-- Every primitive vector $v \in h^\perp$ has nonpositive self-pairing under
`B.HasHodgeIndexAt h`. -/
theorem HasHodgeIndexAt.nonpos_of_mem {B : LinearMap.BilinForm R N} {h v : N}
    (hH : B.HasHodgeIndexAt h) (hv : v ∈ B.primitiveSubmodule h) : B v v ≤ 0 := (hH.2 v hv).1

/-- Any primitive vector $v \in h^\perp$ of self-pairing zero vanishes under
`B.HasHodgeIndexAt h`. -/
theorem HasHodgeIndexAt.eq_zero_of_mem_of_norm_eq_zero {B : LinearMap.BilinForm R N} {h v : N}
    (hH : B.HasHodgeIndexAt h) (hv : v ∈ B.primitiveSubmodule h) (hv0 : B v v = 0) :
    v = 0 := (hH.2 v hv).2 hv0

/-- On $h^\perp$, a vector is nonzero if and only if its self-pairing is strictly negative. -/
theorem HasHodgeIndexAt.norm_neg_iff_of_mem {B : LinearMap.BilinForm R N} {h v : N}
    (hH : B.HasHodgeIndexAt h) (hv : v ∈ B.primitiveSubmodule h) :
    B v v < 0 ↔ v ≠ 0 := by
  refine ⟨fun hlt hv0 ↦ by simp [hv0] at hlt, fun hne ↦ lt_of_le_of_ne (hH.nonpos_of_mem hv) ?_⟩
  exact fun heq ↦ hne (hH.eq_zero_of_mem_of_norm_eq_zero hv heq)

/-- Any vector orthogonal to `h` with nonnegative self-pairing must be zero:
$0 \le B(x, x) \text{ and } B(h, x) = 0 \implies x = 0$. -/
theorem HasHodgeIndexAt.eq_zero_of_nonneg_of_ortho {B : LinearMap.BilinForm R N} {h x : N}
    (hH : B.HasHodgeIndexAt h) (hxx : 0 ≤ B x x) (hhx : B h x = 0) : x = 0 :=
  hH.eq_zero_of_mem_of_norm_eq_zero hhx (le_antisymm (hH.nonpos_of_mem hhx) hxx)

/-- Transfer of the Hodge index condition across linear equivalences. -/
theorem hasHodgeIndexAt_congr {N' : Type*} [AddCommMonoid N'] [Module R N']
    (e : N ≃ₗ[R] N') (B : LinearMap.BilinForm R N) (h : N) :
    (B.congr e).HasHodgeIndexAt (e h) ↔ B.HasHodgeIndexAt h := by
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ⟨by simpa using hpos, fun v hv ↦ ?_⟩,
    fun ⟨hpos, hneg⟩ ↦ ⟨by simpa using hpos, fun v hv ↦ ?_⟩⟩
  · have hmem : e v ∈ (B.congr e).primitiveSubmodule (e h) := by
      simpa [mem_primitiveSubmodule_iff] using hv
    obtain ⟨hle, heq⟩ := hneg (e v) hmem
    exact ⟨by simpa using hle, fun hv0 ↦ e.injective (by simpa using heq (by simpa using hv0))⟩
  · have hmem : e.symm v ∈ B.primitiveSubmodule h := by
      simpa [mem_primitiveSubmodule_iff] using hv
    obtain ⟨hle, heq⟩ := hneg (e.symm v) hmem
    exact ⟨by simpa using hle,
      fun hv0 ↦ e.symm.injective (by simpa using heq (by simpa using hv0))⟩
end HasHodgeIndexDef
section HodgeIndexTheorem
variable {R N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup N] [Module R N]

/-- **Algebraic Hodge Index Theorem (inequality).** Over a strictly ordered commutative domain `R`,
if symmetric `B` satisfies `B.HasHodgeIndexAt h`, then $B(h, h) B(x, x) \le B(h, x)^2$ for all
$x \in N$. -/
theorem HasHodgeIndexAt.mul_le_sq {B : LinearMap.BilinForm R N} {h : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (x : N) :
    B h h * B x x ≤ B h x ^ 2 := by
  have hle := hH.nonpos_of_mem (B.primitiveProjection_mem_primitiveSubmodule h x)
  rw [B.norm_primitiveProjection_eq hB h x] at hle
  have hsub : B h h * B x x - B h x ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hH.self_pos
  linarith

/-- **Algebraic Hodge Index Theorem (equality criterion via $\pi_h$).** Over a strictly ordered
commutative domain `R`, under `B.HasHodgeIndexAt h` and symmetry of `B`,
$B(h, h) B(x, x) = B(h, x)^2 \iff \pi_h(x) = 0$. -/
theorem HasHodgeIndexAt.mul_eq_sq_iff {B : LinearMap.BilinForm R N} {h : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (x : N) :
    B h h * B x x = B h x ^ 2 ↔ B.primitiveProjection h x = 0 := by
  refine ⟨fun heq ↦ ?_, fun hzero ↦ ?_⟩
  · apply hH.eq_zero_of_mem_of_norm_eq_zero (B.primitiveProjection_mem_primitiveSubmodule h x)
    rw [B.norm_primitiveProjection_eq hB h x, heq, sub_self, mul_zero]
  · have hnorm : B (B.primitiveProjection h x) (B.primitiveProjection h x) = 0 := by simp [hzero]
    rw [B.norm_primitiveProjection_eq hB h x] at hnorm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_left hH.self_pos.ne')

/-- **Algebraic Hodge Index Theorem (collinearity equality criterion).** Under `B.HasHodgeIndexAt h`
and symmetry of `B`, $B(h, h) B(x, x) = B(h, x)^2 \iff B(h, h) \cdot x = B(h, x) \cdot h$. -/
theorem HasHodgeIndexAt.mul_eq_sq_iff_smul_eq {B : LinearMap.BilinForm R N} {h : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (x : N) :
    B h h * B x x = B h x ^ 2 ↔ B h h • x = B h x • h := by
  rw [hH.mul_eq_sq_iff hB x, B.primitiveProjection_eq_zero_iff]

/-- Any vector of strictly positive self-pairing pairs non-trivially with `h`:
$0 < B(x, x) \implies B(h, x) \neq 0$. -/
theorem HasHodgeIndexAt.ne_zero_of_pos_norm {B : LinearMap.BilinForm R N} {h x : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm) (hx : 0 < B x x) : B h x ≠ 0 := by
  intro hzero
  have hle := hH.mul_le_sq hB x
  rw [hzero, zero_pow two_ne_zero] at hle
  exact (not_lt_of_ge hle) (mul_pos hH.self_pos hx)

/-- **Positive-cone pairing positivity.** Under `B.HasHodgeIndexAt h` and symmetry of `B`, any two
vectors $x, y \in N$ with $0 < B(x, x)$, $0 < B(y, y)$, $0 < B(h, x)$, and $0 < B(h, y)$ satisfy
$0 < B(x, y)$. -/
theorem HasHodgeIndexAt.pairing_pos_of_pos_cone {B : LinearMap.BilinForm R N} {h x y : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (hxx : 0 < B x x) (hyy : 0 < B y y) (hhx : 0 < B h x) (hhy : 0 < B h y) :
    0 < B x y := by
  let w : N := B h y • x - B h x • y
  have hw_mem : w ∈ B.primitiveSubmodule h := by
    simp only [w, mem_primitiveSubmodule_iff, map_sub, map_smul, smul_eq_mul]
    ring
  have hw_le : B w w ≤ 0 := hH.nonpos_of_mem hw_mem
  have hw_expand :
      B w w = B h y ^ 2 * B x x + B h x ^ 2 * B y y - 2 * B h x * B h y * B x y := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.eq y x]
    ring
  rw [hw_expand] at hw_le
  have hsum_pos : 0 < B h y ^ 2 * B x x + B h x ^ 2 * B y y :=
    add_pos (mul_pos (pow_pos hhy 2) hxx) (mul_pos (pow_pos hhx 2) hyy)
  have hprod_pos : 0 < (2 * B h x * B h y) * B x y := by linarith
  exact pos_of_mul_pos_right hprod_pos (le_of_lt (mul_pos (mul_pos two_pos hhx) hhy))
end HodgeIndexTheorem

/-! ### Nodal `(-2)`-roots, Picard–Lefschetz reflections, and the K3 Weyl chamber -/

section NodalReflection
variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
/-- An element `δ : N` is a **nodal `(-2)`-root** (or **nodal class**) for `B` if
$B(\delta, \delta) = -2$. -/
def IsNodalRoot (B : LinearMap.BilinForm R N) (δ : N) : Prop :=
  B δ δ = -2

/-- Definitional unfolding of `LinearMap.BilinForm.IsNodalRoot`. -/
theorem isNodalRoot_def (B : LinearMap.BilinForm R N) (δ : N) :
    B.IsNodalRoot δ = (B δ δ = -2) := by rfl

@[simp, grind =] theorem isNodalRoot_iff {B : LinearMap.BilinForm R N} {δ : N} :
    B.IsNodalRoot δ ↔ B δ δ = -2 := Iff.rfl

/-- The self-pairing of a nodal `(-2)`-root is `-2`. -/
theorem IsNodalRoot.apply_self {B : LinearMap.BilinForm R N} {δ : N}
    (hδ : B.IsNodalRoot δ) : B δ δ = -2 := hδ

/-- Negation preserves the nodal `(-2)`-root property. -/
theorem isNodalRoot_neg_iff {B : LinearMap.BilinForm R N} {δ : N} :
    B.IsNodalRoot (-δ) ↔ B.IsNodalRoot δ := by simp [isNodalRoot_iff]

/-- Negating a nodal `(-2)`-root produces a nodal `(-2)`-root. -/
theorem IsNodalRoot.neg {B : LinearMap.BilinForm R N} {δ : N}
    (hδ : B.IsNodalRoot δ) : B.IsNodalRoot (-δ) := isNodalRoot_neg_iff.mpr hδ

/-- Whenever `(2 : R) ≠ 0`, every nodal `(-2)`-root is nonzero. -/
theorem IsNodalRoot.ne_zero [NeZero (2 : R)] {B : LinearMap.BilinForm R N} {δ : N}
    (hδ : B.IsNodalRoot δ) : δ ≠ 0 := by
  rintro rfl
  have h0 : (0 : R) = -2 := by simpa using hδ.apply_self
  exact two_ne_zero (neg_eq_zero.mp h0.symm)

/-- When `(2 : R) ≠ 0`, zero is not a nodal `(-2)`-root. -/
theorem not_isNodalRoot_zero [NeZero (2 : R)] (B : LinearMap.BilinForm R N) :
    ¬ B.IsNodalRoot 0 := fun hδ ↦ hδ.ne_zero rfl

/-- Transfer of nodal `(-2)`-roots across linear equivalences. -/
theorem isNodalRoot_congr {N' : Type*} [AddCommGroup N'] [Module R N']
    (e : N ≃ₗ[R] N') (B : LinearMap.BilinForm R N) (δ : N) :
    (B.congr e).IsNodalRoot (e δ) ↔ B.IsNodalRoot δ := by simp [isNodalRoot_iff]

private lemma nodalReflection_linear_comp_self (B : LinearMap.BilinForm R N) (δ : N)
    (hδ : B.IsNodalRoot δ) :
    (LinearMap.id + (B.flip δ).smulRight δ).comp (LinearMap.id + (B.flip δ).smulRight δ) =
      LinearMap.id := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, flip_apply, map_add, map_smul, hδ.apply_self]
  module

/-- The **Picard–Lefschetz nodal reflection** $s_\delta \colon N \xrightarrow{\sim} N$ along a nodal
$(-2)$-root $\delta$, acting by $s_\delta(x) = x + B(x, \delta) \cdot \delta$. -/
def nodalReflection (B : LinearMap.BilinForm R N) (δ : N) (hδ : B.IsNodalRoot δ) : N ≃ₗ[R] N :=
  LinearEquiv.ofLinearMap (LinearMap.id + (B.flip δ).smulRight δ)
    (LinearMap.id + (B.flip δ).smulRight δ)
    (by exact nodalReflection_linear_comp_self B δ hδ)
    (by exact nodalReflection_linear_comp_self B δ hδ)

/-- Definitional unfolding of the underlying linear map of `LinearMap.BilinForm.nodalReflection`. -/
theorem nodalReflection_def (B : LinearMap.BilinForm R N) (δ : N) (hδ : B.IsNodalRoot δ) :
    (B.nodalReflection δ hδ).toLinearMap = LinearMap.id + (B.flip δ).smulRight δ := by rfl

@[simp, grind =] theorem nodalReflection_apply (B : LinearMap.BilinForm R N) (δ : N)
    (hδ : B.IsNodalRoot δ) (x : N) : B.nodalReflection δ hδ x = x + B x δ • δ := by rfl

@[simp] theorem nodalReflection_symm (B : LinearMap.BilinForm R N) (δ : N)
    (hδ : B.IsNodalRoot δ) : (B.nodalReflection δ hδ).symm = B.nodalReflection δ hδ := by
  ext x; rfl

/-- The Picard–Lefschetz nodal reflection $s_\delta$ is an involution on `N`. -/
theorem nodalReflection_involutive (B : LinearMap.BilinForm R N) (δ : N)
    (hδ : B.IsNodalRoot δ) : Function.Involutive (B.nodalReflection δ hδ) := fun x ↦ by
  simp only [nodalReflection_apply, map_add, map_smul, hδ.apply_self]
  module

/-- Applying a Picard–Lefschetz nodal reflection twice returns the original vector. -/
theorem nodalReflection_nodalReflection (B : LinearMap.BilinForm R N) (δ : N)
    (hδ : B.IsNodalRoot δ) (x : N) :
    B.nodalReflection δ hδ (B.nodalReflection δ hδ x) = x :=
  B.nodalReflection_involutive δ hδ x

@[simp] theorem nodalReflection_trans_self (B : LinearMap.BilinForm R N) (δ : N)
    (hδ : B.IsNodalRoot δ) :
    (B.nodalReflection δ hδ).trans (B.nodalReflection δ hδ) = LinearEquiv.refl R N := by
  ext x; exact B.nodalReflection_nodalReflection δ hδ x

/-- A nodal reflection negates its defining nodal root: $s_\delta(\delta) = -\delta$. -/
theorem nodalReflection_self (B : LinearMap.BilinForm R N) (δ : N) (hδ : B.IsNodalRoot δ) :
    B.nodalReflection δ hδ δ = -δ := by
  rw [nodalReflection_apply, hδ.apply_self]
  module

/-- Every vector $x$ with $B(x, \delta) = 0$ is fixed by $s_\delta$. -/
theorem nodalReflection_eq_self_of_apply_eq_zero (B : LinearMap.BilinForm R N) {δ : N}
    (hδ : B.IsNodalRoot δ) {x : N} (hx : B x δ = 0) : B.nodalReflection δ hδ x = x := by
  rw [nodalReflection_apply, hx, zero_smul, add_zero]

/-- For symmetric `B`, the nodal reflection $s_\delta$ fixes every element of $\delta^\perp$. -/
theorem nodalReflection_eq_self_of_mem_primitiveSubmodule (B : LinearMap.BilinForm R N)
    (hB : B.IsSymm) {δ : N} (hδ : B.IsNodalRoot δ) {x : N} (hx : x ∈ B.primitiveSubmodule δ) :
    B.nodalReflection δ hδ x = x :=
  B.nodalReflection_eq_self_of_apply_eq_zero hδ ((hB.eq x δ).trans hx)

/-- **Isometry property of Picard–Lefschetz nodal reflections.** For symmetric `B` and a nodal
`(-2)`-root `δ`, $B(s_\delta(x), s_\delta(y)) = B(x, y)$ for all $x, y \in N$. -/
theorem map_nodalReflection (B : LinearMap.BilinForm R N) (hB : B.IsSymm) {δ : N}
    (hδ : B.IsNodalRoot δ) (x y : N) :
    B (B.nodalReflection δ hδ x) (B.nodalReflection δ hδ y) = B x y := by
  simp only [nodalReflection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hδ.apply_self, hB.eq δ y]
  ring

/-- Nodal reflections preserve nodal `(-2)`-roots when `B` is symmetric. -/
theorem IsNodalRoot.nodalReflection {B : LinearMap.BilinForm R N} (hB : B.IsSymm) {δ α : N}
    (hδ : B.IsNodalRoot δ) (hα : B.IsNodalRoot α) :
    B.IsNodalRoot (B.nodalReflection δ hδ α) := by
  rw [isNodalRoot_iff, B.map_nodalReflection hB hδ α α]
  exact hα.apply_self

/-- Pairing $s_\delta(x)$ against $\delta$ reverses the sign:
$B(s_\delta(x), \delta) = -B(x, \delta)$. -/
theorem apply_nodalReflection_self_right (B : LinearMap.BilinForm R N) (δ : N)
    (hδ : B.IsNodalRoot δ) (x : N) : B (B.nodalReflection δ hδ x) δ = -B x δ := by
  simp only [nodalReflection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hδ.apply_self]
  ring

/-- Identification of `B.nodalReflection δ hδ` with `Module.reflection` along `-B.flip δ`. -/
theorem nodalReflection_eq_reflection (B : LinearMap.BilinForm R N) (δ : N)
    (hδ : B.IsNodalRoot δ) :
    B.nodalReflection δ hδ =
      Module.reflection (x := δ) (f := -B.flip δ) (by simp [hδ.apply_self]) := by
  ext x; simp [Module.reflection_apply]

/-- On a finite free `R`-module, every Picard–Lefschetz nodal reflection has determinant `-1`. -/
@[simp] theorem det_nodalReflection [Module.Free R N] [Module.Finite R N]
    (B : LinearMap.BilinForm R N) (δ : N) (hδ : B.IsNodalRoot δ) :
    LinearEquiv.det (B.nodalReflection δ hδ) = (-1 : Rˣ) := by
  rw [B.nodalReflection_eq_reflection δ hδ]
  exact Module.det_reflection _
end NodalReflection
section WeylChamber
variable {R N : Type*} [CommSemiring R] [PartialOrder R] [AddCommMonoid N] [Module R N]
/-- The **$h$-positive cone** $\mathcal{C}^+_h(B) := \{x \in N \mid 0 < B(x, x) \text{ and }
0 < B(h, x)\}$ cut out by `h : N`. -/
def posCone (B : LinearMap.BilinForm R N) (h : N) : Set N :=
  {x : N | 0 < B x x ∧ 0 < B h x}

/-- Definitional unfolding of `LinearMap.BilinForm.posCone`. -/
theorem posCone_def (B : LinearMap.BilinForm R N) (h : N) :
    B.posCone h = {x : N | 0 < B x x ∧ 0 < B h x} := by rfl

@[simp, grind =] theorem mem_posCone_iff {B : LinearMap.BilinForm R N} {h x : N} :
    x ∈ B.posCone h ↔ 0 < B x x ∧ 0 < B h x := Iff.rfl

/-- The zero vector does not belong to any `h`-positive cone. -/
theorem zero_notMem_posCone (B : LinearMap.BilinForm R N) (h : N) :
    (0 : N) ∉ B.posCone h := by simp

/-- Any vector `h` with `0 < B h h` belongs to its own positive cone `B.posCone h`. -/
theorem self_mem_posCone {B : LinearMap.BilinForm R N} {h : N} (hh : 0 < B h h) :
    h ∈ B.posCone h := ⟨hh, hh⟩

/-- The **fundamental Weyl chamber** $\mathcal{W}_h(B, \Delta) := \{x \in \mathcal{C}^+_h(B) \mid
\forall \delta \in \Delta,\; 0 \le B(x, \delta)\}$ cut out inside $\mathcal{C}^+_h(B)$ by
$\Delta \subseteq N$. -/
def weylChamber (B : LinearMap.BilinForm R N) (h : N) (Δ : Set N) : Set N :=
  {x : N | x ∈ B.posCone h ∧ ∀ δ ∈ Δ, 0 ≤ B x δ}

/-- Definitional unfolding of `LinearMap.BilinForm.weylChamber`. -/
theorem weylChamber_def (B : LinearMap.BilinForm R N) (h : N) (Δ : Set N) :
    B.weylChamber h Δ = {x : N | x ∈ B.posCone h ∧ ∀ δ ∈ Δ, 0 ≤ B x δ} := by rfl

@[simp, grind =] theorem mem_weylChamber_iff {B : LinearMap.BilinForm R N} {h : N} {Δ : Set N}
    {x : N} : x ∈ B.weylChamber h Δ ↔ x ∈ B.posCone h ∧ ∀ δ ∈ Δ, 0 ≤ B x δ := Iff.rfl

@[simp] theorem weylChamber_empty (B : LinearMap.BilinForm R N) (h : N) :
    B.weylChamber h ∅ = B.posCone h := by ext x; simp

/-- Every Weyl chamber `B.weylChamber h Δ` is contained in the `h`-positive cone `B.posCone h`. -/
theorem weylChamber_subset_posCone (B : LinearMap.BilinForm R N) (h : N) (Δ : Set N) :
    B.weylChamber h Δ ⊆ B.posCone h := fun _ hx ↦ hx.1

/-- Enlarging the root wall set shrinks the Weyl chamber: `B.weylChamber h` is antitone. -/
theorem weylChamber_antitone (B : LinearMap.BilinForm R N) (h : N) :
    Antitone (B.weylChamber h) := fun _ _ hsub _ hx ↦ ⟨hx.1, fun δ hδ ↦ hx.2 δ (hsub hδ)⟩

/-- Any polarization vector `h` with `0 < B h h` lies in `B.weylChamber h Δ` for `Δ ⊆ h^\perp`. -/
theorem self_mem_weylChamber_of_subset_primitiveSubmodule {B : LinearMap.BilinForm R N} {h : N}
    (hh : 0 < B h h) {Δ : Set N} (hΔ : Δ ⊆ B.primitiveSubmodule h) :
    h ∈ B.weylChamber h Δ := by
  refine ⟨B.self_mem_posCone hh, fun δ hδ ↦ ?_⟩
  have hzero : B h δ = 0 := hΔ hδ
  rw [hzero]
end WeylChamber
section WeylChamberRing
variable {R N : Type*} [CommRing R] [PartialOrder R] [AddCommGroup N] [Module R N]
/-- Reflecting across a primitive nodal root $\delta \in h^\perp$ preserves $\mathcal{C}^+_h(B)$
when `B` is symmetric. -/
theorem nodalReflection_mem_posCone_of_mem_primitiveSubmodule {B : LinearMap.BilinForm R N}
    (hB : B.IsSymm) {h δ : N} (hδ : B.IsNodalRoot δ) (hδh : δ ∈ B.primitiveSubmodule h)
    {x : N} (hx : x ∈ B.posCone h) :
    B.nodalReflection δ hδ x ∈ B.posCone h := by
  refine ⟨by rw [B.map_nodalReflection hB hδ x x]; exact hx.1, ?_⟩
  have hfix := B.nodalReflection_eq_self_of_apply_eq_zero hδ (show B h δ = 0 from hδh)
  calc
    0 < B h x := hx.2
    _ = B (B.nodalReflection δ hδ h) (B.nodalReflection δ hδ x) :=
      (B.map_nodalReflection hB hδ h x).symm
    _ = B h (B.nodalReflection δ hδ x) := by rw [hfix]
end WeylChamberRing
section WeylChamberOrdered
variable {R N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup N] [Module R N]

/-- **Wall-crossing sign reversal.** Over a linearly ordered ring, if $B(x, \delta) < 0$ for a nodal
$(-2)$-root $\delta$, then $0 < B(s_\delta(x), \delta)$. -/
theorem apply_nodalReflection_self_pos_of_neg (B : LinearMap.BilinForm R N) {δ : N}
    (hδ : B.IsNodalRoot δ) {x : N} (hx : B x δ < 0) :
    0 < B (B.nodalReflection δ hδ x) δ := by
  rw [B.apply_nodalReflection_self_right δ hδ x]
  exact neg_pos.mpr hx

/-- The $h$-positive cone $\mathcal{C}^+_h(B)$ is closed under positive scalar multiplication. -/
theorem smul_mem_posCone {B : LinearMap.BilinForm R N} {h x : N} {c : R}
    (hc : 0 < c) (hx : x ∈ B.posCone h) : c • x ∈ B.posCone h := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_pos hc (mul_pos hc hx.1)
  · simp only [map_smul, smul_eq_mul]
    exact mul_pos hc hx.2

/-- The Weyl chamber $\mathcal{W}_h(B, \Delta)$ is closed under positive scalar multiplication. -/
theorem smul_mem_weylChamber {B : LinearMap.BilinForm R N} {h : N} {Δ : Set N} {x : N} {c : R}
    (hc : 0 < c) (hx : x ∈ B.weylChamber h Δ) : c • x ∈ B.weylChamber h Δ := by
  refine ⟨B.smul_mem_posCone hc hx.1, fun δ hδ ↦ ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg hc.le (hx.2 δ hδ)

/-- Under `B.HasHodgeIndexAt h` and symmetry of `B`, $\mathcal{C}^+_h(B)$ is closed under
addition. -/
theorem add_mem_posCone {B : LinearMap.BilinForm R N} {h x y : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (hx : x ∈ B.posCone h) (hy : y ∈ B.posCone h) : x + y ∈ B.posCone h := by
  have hxy : 0 < B x y := hH.pairing_pos_of_pos_cone hB hx.1 hy.1 hx.2 hy.2
  refine ⟨?_, by rw [map_add]; exact add_pos hx.2 hy.2⟩
  have hexp : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
    simp only [map_add, LinearMap.add_apply, hB.eq y x]
    ring
  rw [hexp]
  linarith [hx.1, hy.1]

/-- **Additive convexity of the K3 Weyl chamber.** Under `B.HasHodgeIndexAt h` and symmetry of `B`,
$\mathcal{W}_h(B, \Delta)$ is closed under addition. -/
theorem add_mem_weylChamber {B : LinearMap.BilinForm R N} {h : N} {Δ : Set N} {x y : N}
    (hH : B.HasHodgeIndexAt h) (hB : B.IsSymm)
    (hx : x ∈ B.weylChamber h Δ) (hy : y ∈ B.weylChamber h Δ) :
    x + y ∈ B.weylChamber h Δ := by
  refine ⟨B.add_mem_posCone hH hB hx.1 hy.1, fun δ hδ ↦ ?_⟩
  rw [map_add, LinearMap.add_apply]
  exact add_nonneg (hx.2 δ hδ) (hy.2 δ hδ)
end WeylChamberOrdered

/-! ### K3 arithmetic genus, adjunction laws, and Severi's nodal curve genus formula -/

section SeveriGenus
variable {N : Type*} [AddCommGroup N]
/-- The **K3 arithmetic genus** $p_a(D) := 1 + \lfloor B(D, D) / 2 \rfloor \in \mathbb{Z}$ of a
divisor class `D : N` with respect to a $\mathbb{Z}$-bilinear intersection form `B`. -/
def k3ArithmeticGenus (B : LinearMap.BilinForm ℤ N) (D : N) : ℤ :=
  1 + B D D / 2

/-- Definitional unfolding of `LinearMap.BilinForm.k3ArithmeticGenus`. -/
theorem k3ArithmeticGenus_def (B : LinearMap.BilinForm ℤ N) (D : N) :
    B.k3ArithmeticGenus D = 1 + B D D / 2 := by rfl

@[simp] theorem k3ArithmeticGenus_zero (B : LinearMap.BilinForm ℤ N) :
    B.k3ArithmeticGenus 0 = 1 := by simp [k3ArithmeticGenus_def]

@[simp] theorem k3ArithmeticGenus_neg (B : LinearMap.BilinForm ℤ N) (D : N) :
    B.k3ArithmeticGenus (-D) = B.k3ArithmeticGenus D := by simp [k3ArithmeticGenus_def]

@[simp] theorem k3ArithmeticGenus_congr {N' : Type*} [AddCommGroup N'] (e : N ≃ₗ[ℤ] N')
    (B : LinearMap.BilinForm ℤ N) (D : N) :
    (B.congr e).k3ArithmeticGenus (e D) = B.k3ArithmeticGenus D := by simp [k3ArithmeticGenus_def]

/-- **K3 adjunction formula.** Whenever $B(D, D)$ is even, $2 p_a(D) - 2 = B(D, D)$. -/
theorem two_mul_k3ArithmeticGenus_sub_two (B : LinearMap.BilinForm ℤ N) {D : N}
    (hD : Even (B D D)) : 2 * B.k3ArithmeticGenus D - 2 = B D D := by
  obtain ⟨k, hk⟩ := hD
  rw [k3ArithmeticGenus_def, hk]
  omega

/-- Every nodal $(-2)$-root $\delta$ ($B(\delta, \delta) = -2$) has K3 arithmetic genus $0$. -/
theorem k3ArithmeticGenus_of_isNodalRoot (B : LinearMap.BilinForm ℤ N) {δ : N}
    (hδ : B.IsNodalRoot δ) : B.k3ArithmeticGenus δ = 0 := by
  rw [k3ArithmeticGenus_def, hδ.apply_self]
  omega

/-- Every isotropic divisor class $e$ ($B(e, e) = 0$) has K3 arithmetic genus $1$. -/
theorem k3ArithmeticGenus_of_isotropic (B : LinearMap.BilinForm ℤ N) {e : N}
    (he : B e e = 0) : B.k3ArithmeticGenus e = 1 := by
  rw [k3ArithmeticGenus_def, he]
  omega

/-- Any divisor class $D$ with $B(D, D) = 2 d$ has K3 arithmetic genus $d + 1$. -/
theorem k3ArithmeticGenus_of_two_mul (B : LinearMap.BilinForm ℤ N) {D : N} {d : ℤ}
    (hD : B D D = 2 * d) : B.k3ArithmeticGenus D = d + 1 := by
  rw [k3ArithmeticGenus_def, hD]
  omega

/-- Every degree-$2d$ polarization class $h$ has K3 arithmetic genus $p_a(h) = d + 1$. -/
theorem k3ArithmeticGenus_of_isPolarizationClass (B : LinearMap.BilinForm ℤ N) {h : N} {d : ℤ}
    (hp : B.IsPolarizationClass h d) : B.k3ArithmeticGenus h = d + 1 :=
  B.k3ArithmeticGenus_of_two_mul hp.apply_self

/-- For symmetric `B`, the sum of two classes with even self-pairings has even self-pairing. -/
theorem even_apply_add_self (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm) {D₁ D₂ : N}
    (h₁ : Even (B D₁ D₁)) (h₂ : Even (B D₂ D₂)) :
    Even (B (D₁ + D₂) (D₁ + D₂)) := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  refine ⟨k₁ + k₂ + B D₁ D₂, ?_⟩
  simp only [map_add, LinearMap.add_apply, hB.eq D₂ D₁, hk₁, hk₂]
  ring

/-- **Reducible-divisor adjunction identity.** For symmetric `B` and $D_1, D_2 \in N$ with
$B(D_1, D_1)$ and $B(D_2, D_2)$ even, $p_a(D_1 + D_2) = p_a(D_1) + p_a(D_2) + B(D_1, D_2) - 1$. -/
theorem k3ArithmeticGenus_add (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm) {D₁ D₂ : N}
    (h₁ : Even (B D₁ D₁)) (h₂ : Even (B D₂ D₂)) :
    B.k3ArithmeticGenus (D₁ + D₂) =
      B.k3ArithmeticGenus D₁ + B.k3ArithmeticGenus D₂ + B D₁ D₂ - 1 := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  have hsum : B (D₁ + D₂) (D₁ + D₂) = 2 * (k₁ + k₂ + B D₁ D₂) := by
    simp only [map_add, LinearMap.add_apply, hB.eq D₂ D₁, hk₁, hk₂]
    ring
  rw [B.k3ArithmeticGenus_of_two_mul hsum, k3ArithmeticGenus_def, k3ArithmeticGenus_def, hk₁, hk₂]
  omega

/-- Difference adjunction identity: $p_a(D_1 - D_2) = p_a(D_1) + p_a(D_2) - B(D_1, D_2) - 1$ when
$B(D_1, D_1)$ and $B(D_2, D_2)$ are even. -/
theorem k3ArithmeticGenus_sub (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm) {D₁ D₂ : N}
    (h₁ : Even (B D₁ D₁)) (h₂ : Even (B D₂ D₂)) :
    B.k3ArithmeticGenus (D₁ - D₂) =
      B.k3ArithmeticGenus D₁ + B.k3ArithmeticGenus D₂ - B D₁ D₂ - 1 := by
  have h₂' : Even (B (-D₂) (-D₂)) := by simpa using h₂
  simpa [sub_eq_add_neg] using B.k3ArithmeticGenus_add hB h₁ h₂'

/-- Picard–Lefschetz nodal reflections preserve the K3 arithmetic genus when `B` is symmetric. -/
theorem k3ArithmeticGenus_nodalReflection (B : LinearMap.BilinForm ℤ N) (hB : B.IsSymm)
    {δ : N} (hδ : B.IsNodalRoot δ) (D : N) :
    B.k3ArithmeticGenus (B.nodalReflection δ hδ D) = B.k3ArithmeticGenus D := by
  rw [k3ArithmeticGenus_def, k3ArithmeticGenus_def, B.map_nodalReflection hB hδ D D]

/-- The **Severi geometric genus** $g_{\mathrm{Sev}}(D, \delta) := p_a(D) - \delta \in \mathbb{Z}$
of a nodal curve in $|D|$ with `δ : ℕ` ordinary double points on a K3 surface. -/
def severiGeometricGenus (B : LinearMap.BilinForm ℤ N) (D : N) (δ : ℕ) : ℤ :=
  B.k3ArithmeticGenus D - δ

/-- Definitional unfolding of `LinearMap.BilinForm.severiGeometricGenus`. -/
theorem severiGeometricGenus_def (B : LinearMap.BilinForm ℤ N) (D : N) (δ : ℕ) :
    B.severiGeometricGenus D δ = B.k3ArithmeticGenus D - δ := by rfl

@[simp] theorem severiGeometricGenus_zero_nodes (B : LinearMap.BilinForm ℤ N) (D : N) :
    B.severiGeometricGenus D 0 = B.k3ArithmeticGenus D := by simp [severiGeometricGenus_def]

@[simp] theorem severiGeometricGenus_succ (B : LinearMap.BilinForm ℤ N) (D : N) (δ : ℕ) :
    B.severiGeometricGenus D (δ + 1) = B.severiGeometricGenus D δ - 1 := by
  rw [severiGeometricGenus_def, severiGeometricGenus_def]; omega

/-- **Severi's nodal curve genus formula in degree $2d$.** When $B(D, D) = 2 d$,
$g_{\mathrm{Sev}}(D, \delta) = d + 1 - \delta$. -/
theorem severiGeometricGenus_of_two_mul (B : LinearMap.BilinForm ℤ N) {D : N} {d : ℤ}
    (hD : B D D = 2 * d) (δ : ℕ) : B.severiGeometricGenus D δ = d + 1 - δ := by
  rw [severiGeometricGenus_def, B.k3ArithmeticGenus_of_two_mul hD]

/-- **Severi's upper bound on node count**: $0 \le g_{\mathrm{Sev}}(D, \delta) \iff \delta \le
p_a(D)$. -/
@[simp, grind =] theorem severiGeometricGenus_nonneg_iff (B : LinearMap.BilinForm ℤ N) (D : N)
    (δ : ℕ) : 0 ≤ B.severiGeometricGenus D δ ↔ (δ : ℤ) ≤ B.k3ArithmeticGenus D := by
  rw [severiGeometricGenus_def, sub_nonneg]

/-- **Severi's rationality criterion**: $g_{\mathrm{Sev}}(D, \delta) = 0 \iff \delta = p_a(D)$. -/
@[simp, grind =] theorem severiGeometricGenus_eq_zero_iff (B : LinearMap.BilinForm ℤ N) (D : N)
    (δ : ℕ) : B.severiGeometricGenus D δ = 0 ↔ (δ : ℤ) = B.k3ArithmeticGenus D := by
  rw [severiGeometricGenus_def, sub_eq_zero, eq_comm]

/-- In a degree-$2d$ linear system ($B(D, D) = 2 d$), $g_{\mathrm{Sev}}(D, \delta) = 0 \iff
\delta = d + 1$. -/
theorem severiGeometricGenus_eq_zero_iff_of_two_mul (B : LinearMap.BilinForm ℤ N) {D : N} {d : ℤ}
    (hD : B D D = 2 * d) (δ : ℕ) : B.severiGeometricGenus D δ = 0 ↔ (δ : ℤ) = d + 1 := by
  rw [B.severiGeometricGenus_eq_zero_iff, B.k3ArithmeticGenus_of_two_mul hD]

/-- **Strict-transform self-intersection identity under node blowup.** When $B(D, D)$ is even,
$B(D, D) - 4 \delta = (2 g_{\mathrm{Sev}}(D, \delta) - 2) - 2 \delta$. -/
theorem strictTransform_selfIntersection (B : LinearMap.BilinForm ℤ N) {D : N}
    (hD : Even (B D D)) (δ : ℕ) :
    B D D - 4 * (δ : ℤ) = (2 * B.severiGeometricGenus D δ - 2) - 2 * (δ : ℤ) := by
  have hadj := B.two_mul_k3ArithmeticGenus_sub_two hD
  rw [severiGeometricGenus_def]
  omega
end SeveriGenus

/-! ### Concrete rank-`2` polarized Néron–Severi models and Hodge index witnesses -/

section RankTwoModels
/-- The concrete rank-$2$ hyperbolic Néron–Severi bilinear form on $\mathbb{Z} \times \mathbb{Z}$
of polarization half-degree `d : ℤ`, given by
$B_d\bigl((x_1, y_1), (x_2, y_2)\bigr) = 2 d x_1 x_2 - 2 y_1 y_2$. -/
def polarizedRankTwoForm (d : ℤ) : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  (2 * d) • linMulLin (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ) -
    (2 : ℤ) • linMulLin (LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)

/-- Definitional unfolding of `LinearMap.BilinForm.polarizedRankTwoForm`. -/
theorem polarizedRankTwoForm_def (d : ℤ) :
    polarizedRankTwoForm d =
      (2 * d) • linMulLin (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ) -
        (2 : ℤ) • linMulLin (LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) := by rfl

@[simp, grind =] theorem polarizedRankTwoForm_apply (d : ℤ) (u v : ℤ × ℤ) :
    polarizedRankTwoForm d u v = 2 * d * u.1 * v.1 - 2 * u.2 * v.2 := by
  change ((2 * d) * (u.1 * v.1) - 2 * (u.2 * v.2) : ℤ) = 2 * d * u.1 * v.1 - 2 * u.2 * v.2
  ring

/-- Every rank-$2$ model `polarizedRankTwoForm d` is symmetric. -/
theorem isSymm_polarizedRankTwoForm (d : ℤ) : (polarizedRankTwoForm d).IsSymm :=
  ⟨fun u v ↦ by simp only [polarizedRankTwoForm_apply]; ring⟩

/-- Every rank-$2$ model `polarizedRankTwoForm d` is an even $\mathbb{Z}$-bilinear form. -/
theorem even_polarizedRankTwoForm_self (d : ℤ) (u : ℤ × ℤ) :
    Even (polarizedRankTwoForm d u u) :=
  ⟨d * u.1 * u.1 - u.2 * u.2, by simp only [polarizedRankTwoForm_apply]; ring⟩

/-- Whenever `d ≠ 0`, `polarizedRankTwoForm d` is nondegenerate on `ℤ × ℤ`. -/
theorem nondegenerate_polarizedRankTwoForm {d : ℤ} (hd : d ≠ 0) :
    (polarizedRankTwoForm d).Nondegenerate := by
  refine (isSymm_polarizedRankTwoForm d).isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_
  have h1 : 2 * d * u.1 = 0 := by simpa using hu (1, 0)
  have h2 : -2 * u.2 = 0 := by simpa using hu (0, 1)
  have hu1 : u.1 = 0 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hd)
  have hu2 : u.2 = 0 := by omega
  exact Prod.ext hu1 hu2

/-- For every integer $d \ge 1$, $h = (1, 0)$ is a degree-$2d$ polarization class for
`polarizedRankTwoForm d`. -/
theorem isPolarizationClass_polarizedRankTwoForm {d : ℤ} (hd : 1 ≤ d) :
    (polarizedRankTwoForm d).IsPolarizationClass (1, 0) d := ⟨by omega, by simp⟩

/-- For $d \ge 1$, $u = (x, y) \in \mathbb{Z} \times \mathbb{Z}$ lies in $(1, 0)^\perp$ for
`polarizedRankTwoForm d` if and only if $x = 0$. -/
theorem mem_primitiveSubmodule_polarizedRankTwoForm_iff {d : ℤ} (hd : 1 ≤ d) (u : ℤ × ℤ) :
    u ∈ (polarizedRankTwoForm d).primitiveSubmodule (1, 0) ↔ u.1 = 0 := by
  rw [mem_primitiveSubmodule_iff, polarizedRankTwoForm_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hprod : (2 * d) * u.1 = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (by omega)

/-- For $d \ge 1$, the primitive submodule $(1, 0)^\perp$ of `polarizedRankTwoForm d` equals
$\{0\} \times \mathbb{Z} = \mathrm{range}(\mathrm{inr})$. -/
theorem primitiveSubmodule_polarizedRankTwoForm_eq_range_inr {d : ℤ} (hd : 1 ≤ d) :
    (polarizedRankTwoForm d).primitiveSubmodule (1, 0) =
      LinearMap.range (LinearMap.inr ℤ ℤ ℤ) := by
  ext u
  rw [mem_primitiveSubmodule_polarizedRankTwoForm_iff hd, LinearMap.mem_range]
  exact ⟨fun hu ↦ ⟨u.2, Prod.ext hu.symm rfl⟩, fun ⟨_, hy⟩ ↦ by rw [← hy]; rfl⟩

/-- For $d \ge 1$, `(polarizedRankTwoForm d, (1, 0))` satisfies the Hodge index condition at
$h = (1, 0)$. -/
theorem hasHodgeIndexAt_polarizedRankTwoForm {d : ℤ} (hd : 1 ≤ d) :
    (polarizedRankTwoForm d).HasHodgeIndexAt (1, 0) := by
  refine ⟨by simp; omega, fun v hv ↦ ?_⟩
  have hv1 : v.1 = 0 := (mem_primitiveSubmodule_polarizedRankTwoForm_iff hd v).mp hv
  have hnorm : polarizedRankTwoForm d v v = -2 * v.2 ^ 2 := by
    rw [polarizedRankTwoForm_apply, hv1]; ring
  rw [hnorm]
  refine ⟨by nlinarith [sq_nonneg v.2], fun h0 ↦ ?_⟩
  have hv2_sq : v.2 ^ 2 = 0 := by linarith
  exact Prod.ext hv1 ((pow_eq_zero_iff two_ne_zero).mp hv2_sq)

/-- The vector $\delta = (0, 1)$ lies in $(1, 0)^\perp$ for `polarizedRankTwoForm d`. -/
theorem snd_mem_primitiveSubmodule_polarizedRankTwoForm (d : ℤ) :
    ((0, 1) : ℤ × ℤ) ∈ (polarizedRankTwoForm d).primitiveSubmodule (1, 0) := by simp

/-- The vector $\delta = (0, 1)$ is a nodal $(-2)$-root of `polarizedRankTwoForm d`. -/
theorem isNodalRoot_polarizedRankTwoForm_snd (d : ℤ) :
    (polarizedRankTwoForm d).IsNodalRoot (0, 1) := by simp [isNodalRoot_iff]

/-- The Picard–Lefschetz reflection across $\delta = (0, 1)$ in `polarizedRankTwoForm d` acts on
$\mathbb{Z} \times \mathbb{Z}$ by $(x, y) \mapsto (x, -y)$. -/
theorem nodalReflection_polarizedRankTwoForm_snd_apply (d : ℤ) (u : ℤ × ℤ) :
    (polarizedRankTwoForm d).nodalReflection (0, 1)
      (isNodalRoot_polarizedRankTwoForm_snd d) u = (u.1, -u.2) := by
  ext
  · simp
  · simp; ring

/-- The nodal $(-2)$-root $\delta = (0, 1)$ has K3 arithmetic genus $0$ under
`polarizedRankTwoForm d`. -/
@[simp] theorem k3ArithmeticGenus_polarizedRankTwoForm_snd (d : ℤ) :
    (polarizedRankTwoForm d).k3ArithmeticGenus (0, 1) = 0 :=
  (polarizedRankTwoForm d).k3ArithmeticGenus_of_isNodalRoot
    (isNodalRoot_polarizedRankTwoForm_snd d)

/-- The vector $h = (1, 0)$ has K3 arithmetic genus $d + 1$ under `polarizedRankTwoForm d`. -/
@[simp] theorem k3ArithmeticGenus_polarizedRankTwoForm_fst (d : ℤ) :
    (polarizedRankTwoForm d).k3ArithmeticGenus (1, 0) = d + 1 :=
  (polarizedRankTwoForm d).k3ArithmeticGenus_of_two_mul (by simp)

/-- For $d \ge 1$, $h = (1, 0)$ is not a nodal $(-2)$-root of `polarizedRankTwoForm d`. -/
theorem not_isNodalRoot_polarizedRankTwoForm_fst {d : ℤ} (hd : 1 ≤ d) :
    ¬ (polarizedRankTwoForm d).IsNodalRoot (1, 0) := by
  rw [isNodalRoot_iff, polarizedRankTwoForm_apply]; omega

/-- The nodal vector $\delta = (0, 1)$ never satisfies the Hodge index condition for
`polarizedRankTwoForm d`, since $B_d(\delta, \delta) = -2 \not> 0$. -/
theorem not_hasHodgeIndexAt_polarizedRankTwoForm_snd (d : ℤ) :
    ¬ (polarizedRankTwoForm d).HasHodgeIndexAt (0, 1) := by
  rw [hasHodgeIndexAt_iff, polarizedRankTwoForm_apply]; omega

/-- The nodal vector $\delta = (0, 1)$ is not a polarization class for any `e : ℤ` under
`polarizedRankTwoForm d`. -/
theorem not_isPolarizationClass_polarizedRankTwoForm_snd (d e : ℤ) :
    ¬ (polarizedRankTwoForm d).IsPolarizationClass (0, 1) e := by
  rw [isPolarizationClass_iff, polarizedRankTwoForm_apply]; omega

/-- Non-vacuity and non-tautology witness for `IsPolarizationClass` on $\mathbb{Z} \times
\mathbb{Z}$ (`d ≥ 1`). -/
theorem exists_isPolarizationClass_and_not_polarizedRankTwoForm {d : ℤ} (hd : 1 ≤ d) :
    (∃ v : ℤ × ℤ, (polarizedRankTwoForm d).IsPolarizationClass v d) ∧
      (∃ v : ℤ × ℤ, ¬ (polarizedRankTwoForm d).IsPolarizationClass v d) :=
  ⟨⟨(1, 0), isPolarizationClass_polarizedRankTwoForm hd⟩,
    ⟨(0, 1), not_isPolarizationClass_polarizedRankTwoForm_snd d d⟩⟩

/-- Non-vacuity and non-tautology witness for `HasHodgeIndexAt` on $\mathbb{Z} \times \mathbb{Z}$
(`d ≥ 1`). -/
theorem exists_hasHodgeIndexAt_and_not_polarizedRankTwoForm {d : ℤ} (hd : 1 ≤ d) :
    (∃ v : ℤ × ℤ, (polarizedRankTwoForm d).HasHodgeIndexAt v) ∧
      (∃ v : ℤ × ℤ, ¬ (polarizedRankTwoForm d).HasHodgeIndexAt v) :=
  ⟨⟨(1, 0), hasHodgeIndexAt_polarizedRankTwoForm hd⟩,
    ⟨(0, 1), not_hasHodgeIndexAt_polarizedRankTwoForm_snd d⟩⟩

/-- Non-vacuity and non-tautology witness for `IsNodalRoot` on $\mathbb{Z} \times \mathbb{Z}$
(`d ≥ 1`). -/
theorem exists_isNodalRoot_and_not_polarizedRankTwoForm {d : ℤ} (hd : 1 ≤ d) :
    (∃ v : ℤ × ℤ, (polarizedRankTwoForm d).IsNodalRoot v) ∧
      (∃ v : ℤ × ℤ, ¬ (polarizedRankTwoForm d).IsNodalRoot v) :=
  ⟨⟨(0, 1), isNodalRoot_polarizedRankTwoForm_snd d⟩,
    ⟨(1, 0), not_isNodalRoot_polarizedRankTwoForm_fst hd⟩⟩

/-- Active wall-crossing witness on $\mathbb{Z} \times \mathbb{Z}$ (`d ≥ 1`): $(2, 1)$ lies in
`posCone` outside `weylChamber` for $\Delta = \{(0, 1)\}$, and reflection across $(0, 1)$ maps
$(2, 1)$ into `weylChamber`. -/
theorem wallCrossing_witness_polarizedRankTwoForm {d : ℤ} (hd : 1 ≤ d) :
    ((2, 1) : ℤ × ℤ) ∈ (polarizedRankTwoForm d).posCone (1, 0) ∧
      ((2, 1) : ℤ × ℤ) ∉ (polarizedRankTwoForm d).weylChamber (1, 0) {(0, 1)} ∧
      (polarizedRankTwoForm d).nodalReflection (0, 1)
        (isNodalRoot_polarizedRankTwoForm_snd d) (2, 1) ∈
        (polarizedRankTwoForm d).weylChamber (1, 0) {(0, 1)} := by
  rw [nodalReflection_polarizedRankTwoForm_snd_apply]
  refine ⟨⟨by simp; omega, by simp; omega⟩, by simp, ⟨⟨by simp; omega, by simp; omega⟩, by simp⟩⟩
end RankTwoModels
end LinearMap.BilinForm
