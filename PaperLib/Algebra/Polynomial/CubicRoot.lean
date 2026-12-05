module

public import PaperLib.Algebra.Polynomial.QuadCubicClosed

/-!
# Classification of Cubic Root Cardinalities Across All Characteristics

Building on `PaperLib.Algebra.Polynomial.QuadCubicClosed`, this module proves the modular
reductions of `Polynomial.cubicDisc` in characteristics $2$ and $3$ and establishes explicit
polynomial coefficient criteria for the exact cardinalities ($0$, $1$, $2$, $3$, and $\infty$) of
`Polynomial.cubicRootSet` over quadratically and cubically closed fields (`IsQuadCubicClosedField`)
across all characteristics ($\mathrm{char}(F) \neq 2, 3$, $\mathrm{char}(F) = 2$, and
$\mathrm{char}(F) = 3$), including depressed-cubic syzygy, critical-point product, `Set.encard`,
and finite `Set.ncard` formulations.

## Main declarations

- `Polynomial.cubicDisc_eq_of_two_eq_zero`, `Polynomial.cubicDisc_eq_of_three_eq_zero`
- `Polynomial.cubicRootSet_eq_empty_iff`, `Polynomial.encard_cubicRootSet_eq_zero_iff`,
  `Polynomial.cubicRootSet_infinite_iff_of_quadCubicClosed`,
  `Polynomial.encard_cubicRootSet_eq_top_iff_of_quadCubicClosed`,
  `Polynomial.encard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero`
- `Polynomial.encard_cubicRootSet_eq_one_iff_of_char_ne`,
  `Polynomial.encard_cubicRootSet_eq_one_iff_depressed_of_char_ne`,
  `Polynomial.encard_cubicRootSet_eq_two_iff_of_char_ne`,
  `Polynomial.encard_cubicRootSet_eq_two_iff_depressed_of_char_ne`,
  `Polynomial.encard_cubicRootSet_eq_three_iff_depressed_of_three_ne_zero`,
  `Polynomial.encard_cubicRootSet_eq_two_iff_critical_of_char_ne`,
  `Polynomial.encard_cubicRootSet_eq_three_iff_critical_of_three_ne_zero`
- `Polynomial.encard_cubicRootSet_eq_one_iff_of_two_eq_zero`,
  `Polynomial.encard_cubicRootSet_eq_two_iff_of_two_eq_zero`,
  `Polynomial.encard_cubicRootSet_eq_three_iff_of_two_eq_zero`
- `Polynomial.encard_cubicRootSet_eq_one_iff_of_three_eq_zero`,
  `Polynomial.encard_cubicRootSet_eq_two_iff_of_three_eq_zero`,
  `Polynomial.encard_cubicRootSet_eq_two_iff_eval_of_three_eq_zero`,
  `Polynomial.encard_cubicRootSet_eq_three_iff_of_three_eq_zero`,
  `Polynomial.encard_cubicRootSet_eq_three_iff_eval_of_three_eq_zero`
- `Polynomial.finite_and_ncard_cubicRootSet_eq_zero_iff`,
  `Polynomial.finite_and_ncard_cubicRootSet_eq_one_iff_of_char_ne`,
  `Polynomial.finite_and_ncard_cubicRootSet_eq_two_iff_of_char_ne`,
  `Polynomial.finite_and_ncard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero`,
  `Polynomial.finite_and_ncard_cubicRootSet_eq_one_iff_of_two_eq_zero`,
  `Polynomial.finite_and_ncard_cubicRootSet_eq_two_iff_of_two_eq_zero`,
  `Polynomial.finite_and_ncard_cubicRootSet_eq_three_iff_of_two_eq_zero`,
  `Polynomial.finite_and_ncard_cubicRootSet_eq_one_iff_of_three_eq_zero`,
  `Polynomial.finite_and_ncard_cubicRootSet_eq_two_iff_of_three_eq_zero`,
  `Polynomial.finite_and_ncard_cubicRootSet_eq_three_iff_of_three_eq_zero`
-/

@[expose] public section

namespace Polynomial

section CubicRootClassification

/-- Over any commutative ring $R$ with $2 = 0$, $\Delta_3(a, b, c, d) = (a d - b c)^2$. -/
theorem cubicDisc_eq_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b c d : R) :
    cubicDisc a b c d = (a * d - b * c) ^ 2 := by
  rw [cubicDisc_def]
  calc b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d
      = (a * d - b * c) ^ 2 + 2 * (-2 * a * c ^ 3 - 2 * b ^ 3 * d - 14 * a ^ 2 * d ^ 2 +
          10 * a * b * c * d) := by ring
    _ = (a * d - b * c) ^ 2 := by rw [h2, zero_mul, add_zero]

/-- Over any commutative ring $R$ with $3 = 0$, $\Delta_3(a, b, c, d) = -(a c^3 - b^2 c^2 + b^3
d)$. -/
theorem cubicDisc_eq_of_three_eq_zero {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a b c d : R) :
    cubicDisc a b c d = -(a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d) := by
  rw [cubicDisc_def]
  calc b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d
      = -(a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d) +
          3 * (-a * c ^ 3 - b ^ 3 * d - 9 * a ^ 2 * d ^ 2 + 6 * a * b * c * d) := by ring
    _ = -(a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d) := by rw [h3, zero_mul, add_zero]

private lemma cubic_splits_of_quadCubicClosed {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) {a : F} (ha : a ≠ 0) (b c d : F) :
    ∃ r₁ r₂ r₃ : F,
      b = -a * (r₁ + r₂ + r₃) ∧
      c = a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) ∧
      d = -a * (r₁ * r₂ * r₃) ∧
      cubicRootSet a b c d = {r₁, r₂, r₃} := by
  obtain ⟨r₁, hr₁⟩ := hF.isCubicClosedField a b c d ha
  obtain ⟨r₂, hr₂⟩ := hF.isQuadClosedField a (a * r₁ + b) (a * r₁ ^ 2 + b * r₁ + c) ha
  set r₃ : F := -r₁ - r₂ - b / a
  have hba : a * r₃ = -a * r₁ - a * r₂ - b := by simp only [r₃]; field_simp [ha]
  have hb : b = -a * (r₁ + r₂ + r₃) := by linear_combination hba
  have hc : c = a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := by linear_combination hr₂ - (r₁ + r₂) * hba
  have hd : d = -a * (r₁ * r₂ * r₃) := by rw [hb, hc] at hr₁; linear_combination hr₁
  refine ⟨r₁, r₂, r₃, hb, hc, hd, ?_⟩
  ext y; rw [mem_cubicRootSet_iff, hb, hc, hd, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff,
    show a * y ^ 3 + -a * (r₁ + r₂ + r₃) * y ^ 2 + a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * y +
      -a * (r₁ * r₂ * r₃) = a * (y - r₁) * (y - r₂) * (y - r₃) by ring]
  simp [mul_eq_zero, sub_eq_zero, ha, or_assoc]

private lemma encard_triple_eq_one_iff {α : Type*} (x y z : α) :
    ({x, y, z} : Set α).encard = 1 ↔ x = y ∧ y = z := by
  rw [Set.encard_eq_one]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨hxy, hyz⟩ ↦ ⟨z, by subst hxy hyz; simp⟩⟩
  have hx : x = w := Set.mem_singleton_iff.mp (hw ▸ Set.mem_insert x {y, z})
  have hy : y = w := Set.mem_singleton_iff.mp (hw ▸ Set.mem_insert_of_mem x (Set.mem_insert y {z}))
  have hz : z = w := Set.mem_singleton_iff.mp
    (hw ▸ Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_singleton z)))
  exact ⟨hx.trans hy.symm, hy.trans hz.symm⟩

private lemma encard_triple_eq_three_iff {α : Type*} (x y z : α) :
    ({x, y, z} : Set α).encard = 3 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨fun h ↦ ?_, fun ⟨hxy, hxz, hyz⟩ ↦ Set.encard_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩⟩
  have hle_two (u v : α) (hs : ({x, y, z} : Set α) = {u, v}) : False := by
    have hle : ({x, y, z} : Set α).encard ≤ 2 := hs ▸
      (Set.encard_insert_le {v} u).trans (by rw [Set.encard_singleton]; decide)
    rw [h] at hle; exact absurd hle (by decide)
  by_cases hxy : x = y; · subst hxy; exact (hle_two x z (by ext; simp)).elim
  by_cases hxz : x = z; · subst hxz; exact (hle_two x y (by ext; simp [or_comm])).elim
  by_cases hyz : y = z; · subst hyz; exact (hle_two x y (by ext; simp)).elim
  exact ⟨hxy, hxz, hyz⟩

private lemma encard_triple_eq_two_iff {α : Type*} (x y z : α) :
    ({x, y, z} : Set α).encard = 2 ↔
      ¬ (x = y ∧ y = z) ∧ ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  refine ⟨fun h ↦ ⟨fun h1 ↦ ?_, fun h3 ↦ ?_⟩, fun ⟨hnot1, hnot3⟩ ↦ ?_⟩
  · have h1' := (encard_triple_eq_one_iff x y z).mpr h1
    rw [h] at h1'; exact absurd h1' (by decide)
  · have h3' := (encard_triple_eq_three_iff x y z).mpr h3
    rw [h] at h3'; exact absurd h3' (by decide)
  · by_cases hxy : x = y
    · subst hxy
      rw [show ({x, x, z} : Set α) = {x, z} by ext; simp,
        Set.encard_pair fun hxz ↦ hnot1 ⟨rfl, hxz⟩]
    · by_cases hxz : x = z
      · subst hxz
        rw [show ({x, y, x} : Set α) = {x, y} by ext; simp [or_comm], Set.encard_pair hxy]
      · have hyz : y = z := by by_contra hyz; exact hnot3 ⟨hxy, hxz, hyz⟩
        subst hyz; rw [show ({x, y, y} : Set α) = {x, y} by ext; simp, Set.encard_pair hxy]

/-- Over a quadratically and cubically closed field $F$, `Polynomial.cubicRootSet` is empty if and
only if $a = 0$, $b = 0$, $c = 0$, and $d \neq 0$. -/
theorem cubicRootSet_eq_empty_iff {F : Type*} [Field F] (hF : IsQuadCubicClosedField F)
    (a b c d : F) : cubicRootSet a b c d = ∅ ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d ≠ 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [cubicRootSet_zero_left, quadRootSet_eq_empty_iff hF.isQuadClosedField]; simp
  · obtain ⟨y, hy⟩ := hF.isCubicClosedField a b c d ha
    exact iff_of_false (Set.Nonempty.ne_empty ⟨y, hy⟩) (fun h ↦ ha h.1)

/-- Over a quadratically and cubically closed field $F$, `Polynomial.cubicRootSet` has extended
cardinality $0$ if and only if $a = 0$, $b = 0$, $c = 0$, and $d \neq 0$. -/
theorem encard_cubicRootSet_eq_zero_iff {F : Type*} [Field F] (hF : IsQuadCubicClosedField F)
    (a b c d : F) : (cubicRootSet a b c d).encard = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d ≠ 0 := by
  rw [Set.encard_eq_zero, cubicRootSet_eq_empty_iff hF]

/-- Over a quadratically and cubically closed field $F$, `Polynomial.cubicRootSet` is infinite if
and only if $a = b = c = d = 0$. -/
theorem cubicRootSet_infinite_iff_of_quadCubicClosed {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (a b c d : F) :
    (cubicRootSet a b c d).Infinite ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have : Infinite F := hF.infinite; exact cubicRootSet_infinite_iff a b c d

/-- Over a quadratically and cubically closed field $F$, `Polynomial.cubicRootSet` has extended
cardinality $\top$ if and only if $a = b = c = d = 0$. -/
theorem encard_cubicRootSet_eq_top_iff_of_quadCubicClosed {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (a b c d : F) :
    (cubicRootSet a b c d).encard = ⊤ ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [Set.encard_eq_top_iff, cubicRootSet_infinite_iff_of_quadCubicClosed hF]

/-- Over a quadratically and cubically closed field $F$ of arbitrary characteristic,
`Polynomial.cubicRootSet` has extended cardinality $3$ if and only if $a \neq 0$ and
`Polynomial.cubicDisc` is nonzero. -/
theorem encard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (a b c d : F) :
    (cubicRootSet a b c d).encard = 3 ↔ a ≠ 0 ∧ cubicDisc a b c d ≠ 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · by_cases h0 : b = 0 ∧ c = 0 ∧ d = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      have : Infinite F := hF.infinite
      simp [cubicRootSet_zero, Set.Infinite.encard_eq Set.infinite_univ]
    · have hle : (cubicRootSet 0 b c d).encard ≤ 2 :=
        cubicRootSet_zero_left b c d ▸ encard_quadRootSet_le_two_of_not_all_zero h0
      refine iff_of_false (fun h3 ↦ ?_) (fun h ↦ h.1 rfl)
      rw [h3] at hle; exact absurd hle (by decide)
  · obtain ⟨r₁, r₂, r₃, hb, hc, hd, hset⟩ := cubic_splits_of_quadCubicClosed hF ha b c d
    rw [hset, encard_triple_eq_three_iff, hb, hc, hd, cubicDisc_C_mul_prod_X_sub_C]
    simp [ha, sub_ne_zero, and_assoc]

private lemma cubic_all_roots_eq_iff_of_three_ne_zero {F : Type*} [Field F]
    (h3 : (3 : F) ≠ 0) {a : F} (ha : a ≠ 0) (r₁ r₂ r₃ : F) :
    (r₁ = r₂ ∧ r₂ = r₃) ↔
      (-a * (r₁ + r₂ + r₃)) ^ 2 - 3 * a * (a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) = 0 ∧
      (-a * (r₁ + r₂ + r₃)) * (a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) -
        9 * a * (-a * (r₁ * r₂ * r₃)) = 0 := by
  refine ⟨fun ⟨h12, h23⟩ ↦ by subst h12 h23; constructor <;> ring, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hp : (r₁ + r₂ + r₃) ^ 2 - 3 * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) = 0 :=
    mul_left_cancel₀ (pow_ne_zero 2 ha) (by linear_combination h1)
  have hq : (r₁ + r₂ + r₃) * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) - 9 * (r₁ * r₂ * r₃) = 0 :=
    mul_left_cancel₀ (pow_ne_zero 2 ha) (by linear_combination -h2)
  have hc1 : 2 * r₁ - r₂ - r₃ = 0 := (pow_eq_zero_iff (n := 3) (by decide)).mp
    (by linear_combination (8 * r₁ - r₂ - r₃) * hp - 3 * hq : (2 * r₁ - r₂ - r₃) ^ 3 = 0)
  have hc2 : 2 * r₂ - r₁ - r₃ = 0 := (pow_eq_zero_iff (n := 3) (by decide)).mp
    (by linear_combination (8 * r₂ - r₁ - r₃) * hp - 3 * hq : (2 * r₂ - r₁ - r₃) ^ 3 = 0)
  have h12 : r₁ = r₂ := mul_left_cancel₀ h3 (by linear_combination hc1 - hc2)
  exact ⟨h12, by rw [h12] at hc1; linear_combination hc1⟩

private lemma depressed_P_eq_zero_iff {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (a b c : F) :
    a * c - b ^ 2 / 3 = 0 ↔ b ^ 2 - 3 * a * c = 0 := by
  rw [show b ^ 2 - 3 * a * c = -3 * (a * c - b ^ 2 / 3) by field_simp [h3]; ring, mul_eq_zero]
  simp [h3]

private lemma cubic_triple_root_cond_eq_depressed {F : Type*} [Field F]
    (h3 : (3 : F) ≠ 0) {a : F} (ha : a ≠ 0) (b c d : F) :
    (b ^ 2 - 3 * a * c = 0 ∧ b * c - 9 * a * d = 0) ↔
      (a * c - b ^ 2 / 3 = 0 ∧ a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27 = 0) := by
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
  rw [depressed_P_eq_zero_iff h3]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mul_left_cancel₀ h27 ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, mul_left_cancel₀ (mul_ne_zero h3 ha) ?_⟩⟩
  · rw [show 27 * (a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27) =
        2 * b * (b ^ 2 - 3 * a * c) - 3 * a * (b * c - 9 * a * d) by field_simp [h3, h27]; ring,
      h1, h2]; ring
  · rw [show 3 * a * (b * c - 9 * a * d) =
        2 * b * (b ^ 2 - 3 * a * c) - 27 * (a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27) by
        field_simp [h3, h27]; ring, h1, h2]; ring

private lemma depressed_Q_eq_zero_of_P_eq_zero_of_disc_eq_zero {F : Type*} [Field F]
    (h3 : (3 : F) ≠ 0) {a b c d : F} (hP : a * c - b ^ 2 / 3 = 0)
    (hdisc : cubicDisc a b c d = 0) :
    a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27 = 0 := by
  have hsyz := depressed_cubic_syzygy h3 a b c d
  rw [hP, hdisc, mul_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, sub_zero] at hsyz
  have h27 : (-27 : F) ≠ 0 := by
    rw [show (-27 : F) = -(3 ^ 3) by norm_num]; exact neg_ne_zero.mpr (pow_ne_zero 3 h3)
  exact (pow_eq_zero_iff (n := 2) (by decide)).mp ((mul_eq_zero.mp hsyz).resolve_left h27)

private lemma mul_evalCubic_critical_points_eq_zero_iff {F : Type*} [Field F]
    (h3 : (3 : F) ≠ 0) {a b c d s : F} (ha : a ≠ 0) (hs : s ^ 2 = b ^ 2 - 3 * a * c) :
    evalCubic a b c d ((-b + s) / (3 * a)) * evalCubic a b c d ((-b - s) / (3 * a)) = 0 ↔
      cubicDisc a b c d = 0 := by
  have hcrit := mul_evalCubic_critical_points (d := d) h3 ha hs
  have h27a2 : 27 * a ^ 2 ≠ 0 := by
    rw [show (27 : F) = 3 ^ 3 by norm_num]; exact mul_ne_zero (pow_ne_zero 3 h3) (pow_ne_zero 2 ha)
  exact ⟨fun hp ↦ by rw [hp, mul_zero] at hcrit; exact neg_eq_zero.mp hcrit.symm,
    fun hd ↦ by rw [hd, neg_zero] at hcrit; exact (mul_eq_zero.mp hcrit).resolve_left h27a2⟩

/-- Over a quadratically and cubically closed field $F$ with $2 \neq 0$ and $3 \neq 0$,
`Polynomial.cubicRootSet` has extended cardinality $1$ if and only if $(a = 0 \land b = 0 \land c
\neq 0)$, $(a = 0 \land b \neq 0 \land c^2 - 4 b d = 0)$, or $(a \neq 0 \land b^2 - 3 a c = 0 \land
b c - 9 a d = 0)$. -/
theorem encard_cubicRootSet_eq_one_iff_of_char_ne {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 1 ↔
      (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - 4 * b * d = 0) ∨
      (a ≠ 0 ∧ b ^ 2 - 3 * a * c = 0 ∧ b * c - 9 * a * d = 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [cubicRootSet_zero_left,
      encard_quadRootSet_eq_one_iff_of_two_ne_zero hF.isQuadClosedField h2]; simp
  · obtain ⟨r₁, r₂, r₃, hb, hc, hd, hset⟩ := cubic_splits_of_quadCubicClosed hF ha b c d
    rw [hset, encard_triple_eq_one_iff, hb, hc, hd,
      cubic_all_roots_eq_iff_of_three_ne_zero h3 ha]; simp [ha]

/-- Depressed-cubic variant of `Polynomial.encard_cubicRootSet_eq_one_iff_of_char_ne`. -/
theorem encard_cubicRootSet_eq_one_iff_depressed_of_char_ne {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 1 ↔
      (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - 4 * b * d = 0) ∨
      (a ≠ 0 ∧ a * c - b ^ 2 / 3 = 0 ∧ a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27 = 0) := by
  rw [encard_cubicRootSet_eq_one_iff_of_char_ne hF h2 h3]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · simp [ha, cubic_triple_root_cond_eq_depressed h3 ha]

/-- Over a quadratically and cubically closed field $F$ with $2 \neq 0$ and $3 \neq 0$,
`Polynomial.cubicRootSet` has extended cardinality $2$ if and only if $(a = 0 \land b \neq 0 \land
c^2 - 4 b d \neq 0)$ or $(a \neq 0 \land b^2 - 3 a c \neq 0 \land \Delta_3(a, b, c, d) = 0)$. -/
theorem encard_cubicRootSet_eq_two_iff_of_char_ne {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 2 ↔
      (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - 4 * b * d ≠ 0) ∨
      (a ≠ 0 ∧ b ^ 2 - 3 * a * c ≠ 0 ∧ cubicDisc a b c d = 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [cubicRootSet_zero_left,
      encard_quadRootSet_eq_two_iff_of_two_ne_zero hF.isQuadClosedField h2]; simp
  · obtain ⟨r₁, r₂, r₃, hb, hc, hd, hset⟩ := cubic_splits_of_quadCubicClosed hF ha b c d
    rw [hset, encard_triple_eq_two_iff,
      cubic_all_roots_eq_iff_of_three_ne_zero h3 ha, ← hb, ← hc, ← hd]
    have h3iff : (r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃) ↔ cubicDisc a b c d ≠ 0 := by
      rw [hb, hc, hd, cubicDisc_C_mul_prod_X_sub_C]; simp [ha, sub_ne_zero, and_assoc]
    rw [h3iff, not_not]
    refine ⟨fun ⟨hnot, hdisc⟩ ↦ Or.inr ⟨ha, fun hb2 ↦ hnot ⟨hb2, ?_⟩, hdisc⟩, ?_⟩
    · have hP := (depressed_P_eq_zero_iff h3 a b c).mpr hb2
      exact ((cubic_triple_root_cond_eq_depressed h3 ha b c d).mpr
        ⟨hP, depressed_Q_eq_zero_of_P_eq_zero_of_disc_eq_zero h3 hP hdisc⟩).2
    · rintro (⟨rfl, -⟩ | ⟨_, hb2, hdisc⟩); · exact (ha rfl).elim
      exact ⟨fun ⟨h1, _⟩ ↦ hb2 h1, hdisc⟩

/-- Depressed-cubic variant of `Polynomial.encard_cubicRootSet_eq_two_iff_of_char_ne`. -/
theorem encard_cubicRootSet_eq_two_iff_depressed_of_char_ne {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 2 ↔
      (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - 4 * b * d ≠ 0) ∨
      (a ≠ 0 ∧ -27 * (a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27) ^ 2 -
          4 * (a * c - b ^ 2 / 3) ^ 3 = 0 ∧
        (a * c - b ^ 2 / 3 ≠ 0 ∨ a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27 ≠ 0)) := by
  rw [encard_cubicRootSet_eq_two_iff_of_char_ne hF h2 h3, depressed_cubic_syzygy h3]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, -⟩ | ⟨_, hb2, hdisc⟩); · exact (ha rfl).elim
      exact Or.inr ⟨ha, by rw [hdisc, mul_zero],
        Or.inl fun hP ↦ hb2 ((depressed_P_eq_zero_iff h3 a b c).mp hP)⟩
    · rintro (⟨rfl, -⟩ | ⟨_, hmul, hor⟩); · exact (ha rfl).elim
      have hdisc : cubicDisc a b c d = 0 := (mul_eq_zero.mp hmul).resolve_left ha2
      refine Or.inr ⟨ha, fun hb2 ↦ ?_, hdisc⟩
      have hP := (depressed_P_eq_zero_iff h3 a b c).mpr hb2
      exact hor.elim (· hP) (· (depressed_Q_eq_zero_of_P_eq_zero_of_disc_eq_zero h3 hP hdisc))

/-- Depressed-cubic variant of `Polynomial.encard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero` away
from characteristic $3$. -/
theorem encard_cubicRootSet_eq_three_iff_depressed_of_three_ne_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) ≠ 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 3 ↔
      a ≠ 0 ∧ -27 * (a ^ 2 * d - a * b * c / 3 + 2 * b ^ 3 / 27) ^ 2 -
        4 * (a * c - b ^ 2 / 3) ^ 3 ≠ 0 := by
  rw [encard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero hF, depressed_cubic_syzygy h3]
  rcases eq_or_ne a 0 with rfl | hne <;> simp [*]

/-- Critical-point product criterion for extended cardinality $2$ away from characteristics $2$ and
$3$. -/
theorem encard_cubicRootSet_eq_two_iff_critical_of_char_ne {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {a b c d s : F} (ha : a ≠ 0) (hs : s ^ 2 = b ^ 2 - 3 * a * c) :
    (cubicRootSet a b c d).encard = 2 ↔
      b ^ 2 - 3 * a * c ≠ 0 ∧
      evalCubic a b c d ((-b + s) / (3 * a)) * evalCubic a b c d ((-b - s) / (3 * a)) = 0 := by
  rw [encard_cubicRootSet_eq_two_iff_of_char_ne hF h2 h3,
    mul_evalCubic_critical_points_eq_zero_iff h3 ha hs]; simp [ha]

/-- Critical-point product criterion for extended cardinality $3$ away from characteristic $3$. -/
theorem encard_cubicRootSet_eq_three_iff_critical_of_three_ne_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) ≠ 0)
    {a b c d s : F} (ha : a ≠ 0) (hs : s ^ 2 = b ^ 2 - 3 * a * c) :
    (cubicRootSet a b c d).encard = 3 ↔
      evalCubic a b c d ((-b + s) / (3 * a)) * evalCubic a b c d ((-b - s) / (3 * a)) ≠ 0 := by
  rw [encard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero hF]
  exact ⟨fun ⟨_, hd⟩ ↦ mt (mul_evalCubic_critical_points_eq_zero_iff h3 ha hs).mp hd,
    fun hp ↦ ⟨ha, mt (mul_evalCubic_critical_points_eq_zero_iff h3 ha hs).mpr hp⟩⟩

private lemma cubic_all_roots_eq_iff_of_two_eq_zero {F : Type*} [Field F]
    (h2 : (2 : F) = 0) {a : F} (ha : a ≠ 0) (r₁ r₂ r₃ : F) :
    (r₁ = r₂ ∧ r₂ = r₃) ↔
      a * (-a * (r₁ * r₂ * r₃)) - (-a * (r₁ + r₂ + r₃)) *
        (a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) = 0 ∧
      a * (a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) - (-a * (r₁ + r₂ + r₃)) ^ 2 = 0 := by
  refine ⟨fun ⟨h12, h23⟩ ↦ ?_, fun ⟨h1, h2'⟩ ↦ ?_⟩
  · subst h12 h23
    exact ⟨by calc a * (-a * (r₁ * r₁ * r₁)) -
          -a * (r₁ + r₁ + r₁) * (a * (r₁ * r₁ + r₁ * r₁ + r₁ * r₁))
          = 2 * (4 * a ^ 2 * r₁ ^ 3) := by ring
        _ = 0 := by rw [h2, zero_mul],
      by calc a * (a * (r₁ * r₁ + r₁ * r₁ + r₁ * r₁)) - (-a * (r₁ + r₁ + r₁)) ^ 2
          = 2 * (-3 * a ^ 2 * r₁ ^ 2) := by ring
        _ = 0 := by rw [h2, zero_mul]⟩
  · have hpair : (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃) = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 :
        a ^ 2 * ((r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃)) = 0)).resolve_left (pow_ne_zero 2 ha)
    have hneg_eq (x y : F) (hxy : x + y = 0) : x = y := by
      calc x = (x + y) + y - 2 * y := by ring
        _ = y := by rw [hxy, h2]; ring
    have hsq_sum : (r₁ + r₂ + r₃) ^ 2 - (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) = 0 :=
      mul_left_cancel₀ (pow_ne_zero 2 ha) (by linear_combination -h2')
    have h_eq_third (u v : F) (huv : (u + u + v) ^ 2 - (u * u + u * v + u * v) = 0) : u = v := by
      have hsq : (u - v) ^ 2 = 0 := by
        calc (u - v) ^ 2 = ((u + u + v) ^ 2 - (u * u + u * v + u * v)) -
            2 * (u ^ 2 + 2 * u * v) := by ring
          _ = 0 := by rw [huv, h2]; ring
      exact sub_eq_zero.mp ((pow_eq_zero_iff (n := 2) (by decide)).mp hsq)
    rcases mul_eq_zero.mp hpair with h12_13 | h23
    · rcases mul_eq_zero.mp h12_13 with h12 | h13
      · obtain rfl := hneg_eq r₁ r₂ h12; exact ⟨rfl, h_eq_third r₁ r₃ hsq_sum⟩
      · obtain rfl := hneg_eq r₁ r₃ h13
        have hr12 := h_eq_third r₁ r₂ (by linear_combination hsq_sum)
        exact ⟨hr12, hr12.symm⟩
    · obtain rfl := hneg_eq r₂ r₃ h23
      exact ⟨(h_eq_third r₂ r₁ (by linear_combination hsq_sum)).symm, rfl⟩

/-- Over a quadratically and cubically closed field $F$ with $2 = 0$, `Polynomial.cubicRootSet` has
extended cardinality $1$ if and only if $(a = 0 \land b = 0 \land c \neq 0)$, $(a = 0 \land b \neq 0
\land c = 0)$, or $(a \neq 0 \land a d - b c = 0 \land a c - b^2 = 0)$. -/
theorem encard_cubicRootSet_eq_one_iff_of_two_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 1 ↔
      (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨
      (a ≠ 0 ∧ a * d - b * c = 0 ∧ a * c - b ^ 2 = 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [cubicRootSet_zero_left,
      encard_quadRootSet_eq_one_iff_of_two_eq_zero hF.isQuadClosedField h2]; simp
  · obtain ⟨r₁, r₂, r₃, hb, hc, hd, hset⟩ := cubic_splits_of_quadCubicClosed hF ha b c d
    rw [hset, encard_triple_eq_one_iff, hb, hc, hd,
      cubic_all_roots_eq_iff_of_two_eq_zero h2 ha]; simp [ha]

/-- Over a quadratically and cubically closed field $F$ with $2 = 0$, `Polynomial.cubicRootSet` has
extended cardinality $3$ if and only if $a \neq 0$ and $a d - b c \neq 0$. -/
theorem encard_cubicRootSet_eq_three_iff_of_two_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 3 ↔ a ≠ 0 ∧ a * d - b * c ≠ 0 := by
  rw [encard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero hF, cubicDisc_eq_of_two_eq_zero h2]; simp

/-- Over a quadratically and cubically closed field $F$ with $2 = 0$, `Polynomial.cubicRootSet` has
extended cardinality $2$ if and only if $(a = 0 \land b \neq 0 \land c \neq 0)$ or $(a \neq 0 \land
a d - b c = 0 \land a c - b^2 \neq 0)$. -/
theorem encard_cubicRootSet_eq_two_iff_of_two_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 2 ↔
      (a = 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨ (a ≠ 0 ∧ a * d - b * c = 0 ∧ a * c - b ^ 2 ≠ 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [cubicRootSet_zero_left,
      encard_quadRootSet_eq_two_iff_of_two_eq_zero hF.isQuadClosedField h2]; simp
  · obtain ⟨r₁, r₂, r₃, hb, hc, hd, hset⟩ := cubic_splits_of_quadCubicClosed hF ha b c d
    have h3iff : (r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃) ↔ a * d - b * c ≠ 0 := by
      have h3' := encard_cubicRootSet_eq_three_iff_of_two_eq_zero hF h2 a b c d
      rw [hset, encard_triple_eq_three_iff] at h3'; simpa [ha] using h3'
    rw [hset, encard_triple_eq_two_iff,
      cubic_all_roots_eq_iff_of_two_eq_zero h2 ha, ← hb, ← hc, ← hd, h3iff, not_not]
    simp only [ha, false_and, false_or]; tauto

private lemma cubic_all_roots_eq_iff_of_three_eq_zero {F : Type*} [Field F]
    (h3 : (3 : F) = 0) {a : F} (ha : a ≠ 0) (r₁ r₂ r₃ : F) :
    (r₁ = r₂ ∧ r₂ = r₃) ↔
      -a * (r₁ + r₂ + r₃) = 0 ∧ a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) = 0 := by
  refine ⟨fun ⟨h12, h23⟩ ↦ ?_, fun ⟨hb, hc⟩ ↦ ?_⟩
  · subst h12 h23
    exact ⟨by calc -a * (r₁ + r₁ + r₁) = 3 * (-a * r₁) := by ring
        _ = 0 := by rw [h3, zero_mul],
      by calc a * (r₁ * r₁ + r₁ * r₁ + r₁ * r₁) = 3 * (a * r₁ ^ 2) := by ring
        _ = 0 := by rw [h3, zero_mul]⟩
  · have hs1 : r₁ + r₂ + r₃ = 0 := (mul_eq_zero.mp hb).resolve_left (neg_ne_zero.mpr ha)
    have hs2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 0 := (mul_eq_zero.mp hc).resolve_left ha
    have h12 : r₁ = r₂ := sub_eq_zero.mp ((pow_eq_zero_iff (n := 3) (by decide)).mp (by
      calc (r₁ - r₂) ^ 3 = (r₁ + r₂ + r₃) * (r₁ ^ 2 - r₂ ^ 2) -
            (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * (r₁ - r₂) - 3 * (r₁ * r₂ * (r₁ - r₂)) := by ring
        _ = 0 := by rw [hs1, hs2, h3]; ring))
    subst h12
    exact ⟨rfl, sub_eq_zero.mp (by
      calc r₁ - r₃ = 3 * r₁ - (r₁ + r₁ + r₃) := by ring
        _ = 0 := by rw [h3, hs1]; ring)⟩

private lemma two_ne_zero_of_three_eq_zero {F : Type*} [Field F] (h3 : (3 : F) = 0) :
    (2 : F) ≠ 0 := fun h2 ↦ one_ne_zero (by calc (1 : F) = 3 - 2 := by norm_num
      _ = 0 := by rw [h3, h2, sub_self])

private lemma quad_disc_eq_of_three_eq_zero {R : Type*} [CommRing R] (h3 : (3 : R) = 0)
    (b c d : R) : c ^ 2 - 4 * b * d = c ^ 2 - b * d := by
  calc c ^ 2 - 4 * b * d = (c ^ 2 - b * d) - 3 * (b * d) := by ring
    _ = c ^ 2 - b * d := by rw [h3, zero_mul, sub_zero]

private lemma evalCubic_div_eq_of_three_eq_zero {F : Type*} [Field F] (h3 : (3 : F) = 0)
    {a b c d : F} (hb : b ≠ 0) :
    b ^ 3 * evalCubic a b c d (c / b) = a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d := by
  have hid : b ^ 3 * evalCubic a b c d (c / b) - (a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d) =
      3 * (b ^ 2 * c ^ 2) := by rw [evalCubic_apply]; field_simp [hb]; ring
  rw [h3, zero_mul] at hid; exact sub_eq_zero.mp hid

/-- Over a quadratically and cubically closed field $F$ with $3 = 0$, `Polynomial.cubicRootSet` has
extended cardinality $1$ if and only if $(a = 0 \land b = 0 \land c \neq 0)$, $(a = 0 \land b \neq 0
\land c^2 - b d = 0)$, or $(a \neq 0 \land b = 0 \land c = 0)$. -/
theorem encard_cubicRootSet_eq_one_iff_of_three_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 1 ↔
      (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - b * d = 0) ∨
      (a ≠ 0 ∧ b = 0 ∧ c = 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [cubicRootSet_zero_left,
      encard_quadRootSet_eq_one_iff_of_two_ne_zero hF.isQuadClosedField
        (two_ne_zero_of_three_eq_zero h3), quad_disc_eq_of_three_eq_zero h3]; simp
  · obtain ⟨r₁, r₂, r₃, hb, hc, _, hset⟩ := cubic_splits_of_quadCubicClosed hF ha b c d
    rw [hset, encard_triple_eq_one_iff, cubic_all_roots_eq_iff_of_three_eq_zero h3 ha, ← hb, ← hc]
    simp [ha]

/-- Over a quadratically and cubically closed field $F$ with $3 = 0$, `Polynomial.cubicRootSet` has
extended cardinality $3$ if and only if $a \neq 0$ and either $(b = 0 \land c \neq 0)$ or $(b \neq 0
\land a c^3 - b^2 c^2 + b^3 d \neq 0)$. -/
theorem encard_cubicRootSet_eq_three_iff_of_three_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 3 ↔
      a ≠ 0 ∧ ((b = 0 ∧ c ≠ 0) ∨ (b ≠ 0 ∧ a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d ≠ 0)) := by
  rw [encard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero hF,
    cubicDisc_eq_of_three_eq_zero h3, neg_ne_zero]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp [ha, pow_eq_zero_iff (n := 3) (by decide)]
    · simp [ha, hb]

/-- Critical-point evaluation variant of
`Polynomial.encard_cubicRootSet_eq_three_iff_of_three_eq_zero` in characteristic $3$. -/
theorem encard_cubicRootSet_eq_three_iff_eval_of_three_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 3 ↔
      a ≠ 0 ∧ ((b = 0 ∧ c ≠ 0) ∨ (b ≠ 0 ∧ evalCubic a b c d (c / b) ≠ 0)) := by
  rw [encard_cubicRootSet_eq_three_iff_of_three_eq_zero hF h3]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [← evalCubic_div_eq_of_three_eq_zero h3 hb]; simp [hb, pow_ne_zero 3 hb]

/-- Over a quadratically and cubically closed field $F$ with $3 = 0$, `Polynomial.cubicRootSet` has
extended cardinality $2$ if and only if $(a = 0 \land b \neq 0 \land c^2 - b d \neq 0)$ or $(a \neq
0 \land b \neq 0 \land a c^3 - b^2 c^2 + b^3 d = 0)$. -/
theorem encard_cubicRootSet_eq_two_iff_of_three_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 2 ↔
      (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - b * d ≠ 0) ∨
      (a ≠ 0 ∧ b ≠ 0 ∧ a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d = 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [cubicRootSet_zero_left,
      encard_quadRootSet_eq_two_iff_of_two_ne_zero hF.isQuadClosedField
        (two_ne_zero_of_three_eq_zero h3), quad_disc_eq_of_three_eq_zero h3]; simp
  · obtain ⟨r₁, r₂, r₃, hb, hc, _, hset⟩ := cubic_splits_of_quadCubicClosed hF ha b c d
    have h3iff : (r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃) ↔
        (b = 0 ∧ c ≠ 0) ∨ (b ≠ 0 ∧ a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d ≠ 0) := by
      have h3' := encard_cubicRootSet_eq_three_iff_of_three_eq_zero hF h3 a b c d
      rw [hset, encard_triple_eq_three_iff] at h3'; simpa [ha] using h3'
    rw [hset, encard_triple_eq_two_iff,
      cubic_all_roots_eq_iff_of_three_eq_zero h3 ha, ← hb, ← hc, h3iff]
    simp only [ha, false_and, false_or]; tauto

/-- Critical-point evaluation variant of
`Polynomial.encard_cubicRootSet_eq_two_iff_of_three_eq_zero` in characteristic $3$. -/
theorem encard_cubicRootSet_eq_two_iff_eval_of_three_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).encard = 2 ↔
      (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - b * d ≠ 0) ∨
      (a ≠ 0 ∧ b ≠ 0 ∧ evalCubic a b c d (c / b) = 0) := by
  rw [encard_cubicRootSet_eq_two_iff_of_three_eq_zero hF h3]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [← evalCubic_div_eq_of_three_eq_zero h3 hb]; simp [hb, pow_ne_zero 3 hb]

end CubicRootClassification

section FiniteCubicRootCard

/-- Finite `Set.ncard` $0$ criterion for `Polynomial.cubicRootSet`. -/
theorem finite_and_ncard_cubicRootSet_eq_zero_iff {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 0 ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d ≠ 0 :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 0).trans
    (encard_cubicRootSet_eq_zero_iff hF a b c d)

/-- Finite `Set.ncard` $1$ criterion for `Polynomial.cubicRootSet` when $2, 3 \neq 0$. -/
theorem finite_and_ncard_cubicRootSet_eq_one_iff_of_char_ne {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 1 ↔
      (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - 4 * b * d = 0) ∨
      (a ≠ 0 ∧ b ^ 2 - 3 * a * c = 0 ∧ b * c - 9 * a * d = 0) :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 1).trans
    (encard_cubicRootSet_eq_one_iff_of_char_ne hF h2 h3 a b c d)

/-- Finite `Set.ncard` $2$ criterion for `Polynomial.cubicRootSet` when $2, 3 \neq 0$. -/
theorem finite_and_ncard_cubicRootSet_eq_two_iff_of_char_ne {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 2 ↔
      (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - 4 * b * d ≠ 0) ∨
      (a ≠ 0 ∧ b ^ 2 - 3 * a * c ≠ 0 ∧ cubicDisc a b c d = 0) :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 2).trans
    (encard_cubicRootSet_eq_two_iff_of_char_ne hF h2 h3 a b c d)

/-- Characteristic-free finite `Set.ncard` $3$ criterion for `Polynomial.cubicRootSet`. -/
theorem finite_and_ncard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 3 ↔
      a ≠ 0 ∧ cubicDisc a b c d ≠ 0 :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 3).trans
    (encard_cubicRootSet_eq_three_iff_cubicDisc_ne_zero hF a b c d)

/-- Finite `Set.ncard` $1$ criterion for `Polynomial.cubicRootSet` in characteristic $2$. -/
theorem finite_and_ncard_cubicRootSet_eq_one_iff_of_two_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 1 ↔
      (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c = 0) ∨
      (a ≠ 0 ∧ a * d - b * c = 0 ∧ a * c - b ^ 2 = 0) :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 1).trans
    (encard_cubicRootSet_eq_one_iff_of_two_eq_zero hF h2 a b c d)

/-- Finite `Set.ncard` $2$ criterion for `Polynomial.cubicRootSet` in characteristic $2$. -/
theorem finite_and_ncard_cubicRootSet_eq_two_iff_of_two_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 2 ↔
      (a = 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨ (a ≠ 0 ∧ a * d - b * c = 0 ∧ a * c - b ^ 2 ≠ 0) :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 2).trans
    (encard_cubicRootSet_eq_two_iff_of_two_eq_zero hF h2 a b c d)

/-- Finite `Set.ncard` $3$ criterion for `Polynomial.cubicRootSet` in characteristic $2$. -/
theorem finite_and_ncard_cubicRootSet_eq_three_iff_of_two_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h2 : (2 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 3 ↔
      a ≠ 0 ∧ a * d - b * c ≠ 0 :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 3).trans
    (encard_cubicRootSet_eq_three_iff_of_two_eq_zero hF h2 a b c d)

/-- Finite `Set.ncard` $1$ criterion for `Polynomial.cubicRootSet` in characteristic $3$. -/
theorem finite_and_ncard_cubicRootSet_eq_one_iff_of_three_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 1 ↔
      (a = 0 ∧ b = 0 ∧ c ≠ 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - b * d = 0) ∨
      (a ≠ 0 ∧ b = 0 ∧ c = 0) :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 1).trans
    (encard_cubicRootSet_eq_one_iff_of_three_eq_zero hF h3 a b c d)

/-- Finite `Set.ncard` $2$ criterion for `Polynomial.cubicRootSet` in characteristic $3$. -/
theorem finite_and_ncard_cubicRootSet_eq_two_iff_of_three_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 2 ↔
      (a = 0 ∧ b ≠ 0 ∧ c ^ 2 - b * d ≠ 0) ∨
      (a ≠ 0 ∧ b ≠ 0 ∧ a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d = 0) :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 2).trans
    (encard_cubicRootSet_eq_two_iff_of_three_eq_zero hF h3 a b c d)

/-- Finite `Set.ncard` $3$ criterion for `Polynomial.cubicRootSet` in characteristic $3$. -/
theorem finite_and_ncard_cubicRootSet_eq_three_iff_of_three_eq_zero {F : Type*} [Field F]
    (hF : IsQuadCubicClosedField F) (h3 : (3 : F) = 0) (a b c d : F) :
    (cubicRootSet a b c d).Finite ∧ (cubicRootSet a b c d).ncard = 3 ↔
      a ≠ 0 ∧ ((b = 0 ∧ c ≠ 0) ∨ (b ≠ 0 ∧ a * c ^ 3 - b ^ 2 * c ^ 2 + b ^ 3 * d ≠ 0)) :=
  (finite_and_ncard_cubicRootSet_eq_iff a b c d 3).trans
    (encard_cubicRootSet_eq_three_iff_of_three_eq_zero hF h3 a b c d)

end FiniteCubicRootCard

end Polynomial
