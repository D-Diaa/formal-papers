module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombCoordinateRing.ComponentRing

/-!
# Glued Coordinate Rings and Global Section Spaces of Rational Combs

Given an aligned nodal rational comb `C : RationalComb k r s` in `ℙʳ_k`, this module constructs the
glued two-chart affine coordinate rings `combChart0 C` (on `U₀ = {X₀ ≠ 0}`) and `combChart1 C`
(on `U₁ = {Xᵣ ≠ 0}`) inside `Fin (s + 1) → RatFunc k`, the affine coordinate functions
`combCoord C j`, `combCoord1 C j`, `combT C`, and `combTInv C`, and the global section subspaces
`combSections C n = H⁰(C₀, 𝒪_{C₀}(n))`, together with their monotonicity, multiplicative closure,
finite-pole exhaustion, and the fundamental intersection identity
`H⁰(𝒪(n)) ∩ t · H⁰(𝒪(n)) = t · H⁰(𝒪(n - 1))`.

## Main declarations

* `AlgebraicGeometry.combChart0`, `AlgebraicGeometry.combChart1`: affine coordinate algebras
  `𝒪_{C₀}(U₀)` and `𝒪_{C₀}(U₁)` glued across all `s * (r + 2)` nodes.
* `AlgebraicGeometry.combCoord`, `AlgebraicGeometry.combCoord1`, `AlgebraicGeometry.combT`,
  `AlgebraicGeometry.combTInv`: affine coordinate functions `X_j / X₀`, `X_j / Xᵣ`, `t = Xᵣ / X₀`,
  and `t⁻¹ = X₀ / Xᵣ` on `C₀`.
* `AlgebraicGeometry.combSections`, `AlgebraicGeometry.mem_combSections_iff`,
  `AlgebraicGeometry.combSections_mono`, `AlgebraicGeometry.combSections_mul_mem`: global section
  spaces `H⁰(C₀, 𝒪_{C₀}(n))` and their graded multiplication.
* `AlgebraicGeometry.combChart0_exists_mem_combSections`,
  `AlgebraicGeometry.combChart1_exists_pow_mul_mem_combSections`: finite-pole exhaustion of the
  two affine coordinate rings by `combSections C N`.
* `AlgebraicGeometry.combSections_inf_mul_combT`: intersection identity
  `H⁰(𝒪(n)) ∩ t · H⁰(𝒪(n)) = t · H⁰(𝒪(n - 1))` for `1 ≤ n`.
-/

@[expose] public section

open scoped Polynomial

namespace AlgebraicGeometry

section CombCoordinateRings

variable {k : Type*} [Field k] {r s : ℕ}

/-- Affine coordinate algebra `𝒪_{C₀}(U₀)` of the rational comb on `U₀ = {X₀ ≠ 0}`, realized
inside `Fin (s + 1) → RatFunc k` by gluing each tooth to the spine at all `r + 2` nodes. -/
noncomputable def combChart0 (C : RationalComb k r s) :
    Subalgebra k (Fin (s + 1) → RatFunc k) where
  carrier := {f | (∀ α, f α ∈ compChart0 C α) ∧
    ∀ (h : ∀ α, f α ∈ compChart0 C α) (i : Fin s) (m : Fin (r + 2)),
      evalCompChart0 C i.succ (C.toothPt i m) (compF_eval_tooth_ne_zero C i m) ⟨f i.succ, h _⟩ =
        evalCompChart0 C 0 (C.spinePt i m) (compF_eval_spine_ne_zero C i m) ⟨f 0, h 0⟩}
  mul_mem' := by
    rintro f g ⟨hf, hfg⟩ ⟨hg, hgg⟩
    refine ⟨fun α ↦ (compChart0 C α).mul_mem (hf α) (hg α), fun h i m ↦ ?_⟩
    have h1 := map_mul (evalCompChart0 C i.succ (C.toothPt i m) (compF_eval_tooth_ne_zero C i m))
      ⟨f i.succ, hf _⟩ ⟨g i.succ, hg _⟩
    have h2 := map_mul (evalCompChart0 C 0 (C.spinePt i m) (compF_eval_spine_ne_zero C i m))
      ⟨f 0, hf 0⟩ ⟨g 0, hg 0⟩
    change evalCompChart0 C i.succ _ _ (⟨f i.succ, hf _⟩ * ⟨g i.succ, hg _⟩) =
      evalCompChart0 C 0 _ _ (⟨f 0, hf 0⟩ * ⟨g 0, hg 0⟩)
    rw [h1, h2, hfg hf i m, hgg hg i m]
  one_mem' := ⟨fun α ↦ (compChart0 C α).one_mem, fun _ i m ↦ by
    change evalCompChart0 C i.succ _ _ 1 = evalCompChart0 C 0 _ _ 1
    simp⟩
  add_mem' := by
    rintro f g ⟨hf, hfg⟩ ⟨hg, hgg⟩
    refine ⟨fun α ↦ (compChart0 C α).add_mem (hf α) (hg α), fun h i m ↦ ?_⟩
    have h1 := map_add (evalCompChart0 C i.succ (C.toothPt i m) (compF_eval_tooth_ne_zero C i m))
      ⟨f i.succ, hf _⟩ ⟨g i.succ, hg _⟩
    have h2 := map_add (evalCompChart0 C 0 (C.spinePt i m) (compF_eval_spine_ne_zero C i m))
      ⟨f 0, hf 0⟩ ⟨g 0, hg 0⟩
    change evalCompChart0 C i.succ _ _ (⟨f i.succ, hf _⟩ + ⟨g i.succ, hg _⟩) =
      evalCompChart0 C 0 _ _ (⟨f 0, hf 0⟩ + ⟨g 0, hg 0⟩)
    rw [h1, h2, hfg hf i m, hgg hg i m]
  zero_mem' := ⟨fun α ↦ (compChart0 C α).zero_mem, fun _ i m ↦ by
    change evalCompChart0 C i.succ _ _ 0 = evalCompChart0 C 0 _ _ 0
    simp⟩
  algebraMap_mem' c := ⟨fun α ↦ (compChart0 C α).algebraMap_mem c, fun _ i m ↦ by
    change evalCompChart0 C i.succ _ _ (algebraMap k (compChart0 C i.succ) c) =
      evalCompChart0 C 0 _ _ (algebraMap k (compChart0 C 0) c)
    simp⟩

/-- Affine coordinate algebra `𝒪_{C₀}(U₁)` of the rational comb on `U₁ = {Xᵣ ≠ 0}`, realized
inside `Fin (s + 1) → RatFunc k` by gluing each tooth to the spine at all `r + 2` nodes. -/
noncomputable def combChart1 (C : RationalComb k r s) :
    Subalgebra k (Fin (s + 1) → RatFunc k) where
  carrier := {f | (∀ α, f α ∈ compChart1 C α) ∧
    ∀ (h : ∀ α, f α ∈ compChart1 C α) (i : Fin s) (m : Fin (r + 2)),
      evalCompChart1 C i.succ (C.toothPt i m) (compG_eval_tooth_ne_zero C i m) ⟨f i.succ, h _⟩ =
        evalCompChart1 C 0 (C.spinePt i m) (compG_eval_spine_ne_zero C i m) ⟨f 0, h 0⟩}
  mul_mem' := by
    rintro f g ⟨hf, hfg⟩ ⟨hg, hgg⟩
    refine ⟨fun α ↦ (compChart1 C α).mul_mem (hf α) (hg α), fun h i m ↦ ?_⟩
    have h1 := map_mul (evalCompChart1 C i.succ (C.toothPt i m) (compG_eval_tooth_ne_zero C i m))
      ⟨f i.succ, hf _⟩ ⟨g i.succ, hg _⟩
    have h2 := map_mul (evalCompChart1 C 0 (C.spinePt i m) (compG_eval_spine_ne_zero C i m))
      ⟨f 0, hf 0⟩ ⟨g 0, hg 0⟩
    change evalCompChart1 C i.succ _ _ (⟨f i.succ, hf _⟩ * ⟨g i.succ, hg _⟩) =
      evalCompChart1 C 0 _ _ (⟨f 0, hf 0⟩ * ⟨g 0, hg 0⟩)
    rw [h1, h2, hfg hf i m, hgg hg i m]
  one_mem' := ⟨fun α ↦ (compChart1 C α).one_mem, fun _ i m ↦ by
    change evalCompChart1 C i.succ _ _ 1 = evalCompChart1 C 0 _ _ 1
    simp⟩
  add_mem' := by
    rintro f g ⟨hf, hfg⟩ ⟨hg, hgg⟩
    refine ⟨fun α ↦ (compChart1 C α).add_mem (hf α) (hg α), fun h i m ↦ ?_⟩
    have h1 := map_add (evalCompChart1 C i.succ (C.toothPt i m) (compG_eval_tooth_ne_zero C i m))
      ⟨f i.succ, hf _⟩ ⟨g i.succ, hg _⟩
    have h2 := map_add (evalCompChart1 C 0 (C.spinePt i m) (compG_eval_spine_ne_zero C i m))
      ⟨f 0, hf 0⟩ ⟨g 0, hg 0⟩
    change evalCompChart1 C i.succ _ _ (⟨f i.succ, hf _⟩ + ⟨g i.succ, hg _⟩) =
      evalCompChart1 C 0 _ _ (⟨f 0, hf 0⟩ + ⟨g 0, hg 0⟩)
    rw [h1, h2, hfg hf i m, hgg hg i m]
  zero_mem' := ⟨fun α ↦ (compChart1 C α).zero_mem, fun _ i m ↦ by
    change evalCompChart1 C i.succ _ _ 0 = evalCompChart1 C 0 _ _ 0
    simp⟩
  algebraMap_mem' c := ⟨fun α ↦ (compChart1 C α).algebraMap_mem c, fun _ i m ↦ by
    change evalCompChart1 C i.succ _ _ (algebraMap k (compChart1 C i.succ) c) =
      evalCompChart1 C 0 _ _ (algebraMap k (compChart1 C 0) c)
    simp⟩

/-- The affine coordinate function `X_j / X₀` on `C₀ ∩ U₀`. -/
noncomputable def combCoord (C : RationalComb k r s) (j : Fin (r + 1)) :
    Fin (s + 1) → RatFunc k :=
  fun α ↦ algebraMap k[X] (RatFunc k) (compPoly C α j) /
    algebraMap k[X] (RatFunc k) (compF C α)

/-- The affine coordinate function `X_j / Xᵣ` on `C₀ ∩ U₁`. -/
noncomputable def combCoord1 (C : RationalComb k r s) (j : Fin (r + 1)) :
    Fin (s + 1) → RatFunc k :=
  fun α ↦ algebraMap k[X] (RatFunc k) (compPoly C α j) /
    algebraMap k[X] (RatFunc k) (compG C α)

/-- The projection coordinate `t = Xᵣ / X₀` on `C₀ ∩ U₀`. -/
noncomputable def combT (C : RationalComb k r s) : Fin (s + 1) → RatFunc k :=
  combCoord C (Fin.last r)

/-- The inverse projection coordinate `t⁻¹ = X₀ / Xᵣ` on `C₀ ∩ U₁`. -/
noncomputable def combTInv (C : RationalComb k r s) : Fin (s + 1) → RatFunc k :=
  combCoord1 C 0

/-- Componentwise formula for the affine coordinate function `combCoord C j` on `U₀`. -/
theorem combCoord_apply (C : RationalComb k r s) (j : Fin (r + 1)) (α : Fin (s + 1)) :
    combCoord C j α = algebraMap k[X] (RatFunc k) (compPoly C α j) /
      algebraMap k[X] (RatFunc k) (compF C α) :=
  rfl

/-- Componentwise formula for the affine coordinate function `combCoord1 C j` on `U₁`. -/
theorem combCoord1_apply (C : RationalComb k r s) (j : Fin (r + 1)) (α : Fin (s + 1)) :
    combCoord1 C j α = algebraMap k[X] (RatFunc k) (compPoly C α j) /
      algebraMap k[X] (RatFunc k) (compG C α) :=
  rfl

/-- Unfolding lemma expressing `combT C` as `combCoord C (Fin.last r)`. -/
theorem combT_def (C : RationalComb k r s) : combT C = combCoord C (Fin.last r) :=
  rfl

/-- Unfolding lemma expressing `combTInv C` as `combCoord1 C 0`. -/
theorem combTInv_def (C : RationalComb k r s) : combTInv C = combCoord1 C 0 :=
  rfl

/-- The `0`-th affine coordinate function `combCoord C 0` on `U₀` equals `1`. -/
@[simp]
theorem combCoord_zero (C : RationalComb k r s) : combCoord C 0 = 1 := by
  ext α
  simp only [combCoord, Pi.one_apply, ← compF_def]
  exact div_self (RatFunc.algebraMap_ne_zero (compF_ne_zero C α))

/-- The `r`-th affine coordinate function `combCoord1 C (Fin.last r)` on `U₁` equals `1`. -/
@[simp]
theorem combCoord1_last (C : RationalComb k r s) : combCoord1 C (Fin.last r) = 1 := by
  ext α
  simp only [combCoord1, Pi.one_apply, ← compG_def]
  exact div_self (RatFunc.algebraMap_ne_zero (compG_ne_zero C α))

/-- The projection coordinate `combT C` and its inverse `combTInv C` satisfy `t * t⁻¹ = 1`. -/
@[simp]
theorem combT_mul_combTInv (C : RationalComb k r s) : combT C * combTInv C = 1 := by
  ext α
  simp only [combT, combTInv, combCoord, combCoord1, Pi.mul_apply, Pi.one_apply, ← compF_def,
    ← compG_def]
  have hF := RatFunc.algebraMap_ne_zero (compF_ne_zero C α)
  have hG := RatFunc.algebraMap_ne_zero (compG_ne_zero C α)
  field_simp [hF, hG]

/-- The inverse projection coordinate `combTInv C` and `combT C` satisfy `t⁻¹ * t = 1`. -/
@[simp]
theorem combTInv_mul_combT (C : RationalComb k r s) : combTInv C * combT C = 1 := by
  rw [mul_comm, combT_mul_combTInv]

/-- Multiplying `combCoord C j` by `combTInv C` yields the `U₁`-chart coordinate
`combCoord1 C j`. -/
theorem combTInv_mul_combCoord (C : RationalComb k r s) (j : Fin (r + 1)) :
    combTInv C * combCoord C j = combCoord1 C j := by
  ext α
  simp only [combTInv, combCoord, combCoord1, Pi.mul_apply, ← compF_def]
  have hF := RatFunc.algebraMap_ne_zero (compF_ne_zero C α)
  field_simp [hF]

/-- Every affine coordinate function `combCoord C j` belongs to the `U₀` ring `combChart0 C`. -/
theorem combCoord_mem_combChart0 (C : RationalComb k r s) (j : Fin (r + 1)) :
    combCoord C j ∈ combChart0 C := by
  refine ⟨fun α ↦ ⟨1, compPoly C α j, by simpa using natDegree_compPoly_le C α j, by
    simp [combCoord]⟩, fun h i m ↦ ?_⟩
  rw [evalCompChart0_eq C i.succ _ _ ⟨combCoord C j i.succ, h _⟩ 1 (compPoly C i.succ j)
      (by simp [combCoord]),
    evalCompChart0_eq C 0 _ _ ⟨combCoord C j 0, h 0⟩ 1 (compPoly C 0 j) (by simp [combCoord])]
  simp only [pow_one, compF_def, compPoly_tooth_eq_nodeRatio_mul_spine]
  have hc := nodeRatio_ne_zero C i m
  have hF := compF_eval_spine_ne_zero C i m
  rw [compF_def] at hF
  field_simp [hc, hF]

/-- Every affine coordinate function `combCoord1 C j` belongs to the `U₁` ring `combChart1 C`. -/
theorem combCoord1_mem_combChart1 (C : RationalComb k r s) (j : Fin (r + 1)) :
    combCoord1 C j ∈ combChart1 C := by
  refine ⟨fun α ↦ ⟨1, compPoly C α j, by simpa using natDegree_compPoly_le C α j, by
    simp [combCoord1]⟩, fun h i m ↦ ?_⟩
  rw [evalCompChart1_eq C i.succ _ _ ⟨combCoord1 C j i.succ, h _⟩ 1 (compPoly C i.succ j)
      (by simp [combCoord1]),
    evalCompChart1_eq C 0 _ _ ⟨combCoord1 C j 0, h 0⟩ 1 (compPoly C 0 j) (by simp [combCoord1])]
  simp only [pow_one, compG_def, compPoly_tooth_eq_nodeRatio_mul_spine]
  have hc := nodeRatio_ne_zero C i m
  have hG := compG_eval_spine_ne_zero C i m
  rw [compG_def] at hG
  field_simp [hc, hG]

/-- The projection coordinate `combT C` belongs to the `U₀` coordinate ring `combChart0 C`. -/
theorem combT_mem_combChart0 (C : RationalComb k r s) : combT C ∈ combChart0 C :=
  combCoord_mem_combChart0 C (Fin.last r)

/-- The inverse projection coordinate `combTInv C` belongs to the `U₁` coordinate ring
`combChart1 C`. -/
theorem combTInv_mem_combChart1 (C : RationalComb k r s) : combTInv C ∈ combChart1 C :=
  combCoord1_mem_combChart1 C 0

/-- Global sections `H⁰(C₀, 𝒪_{C₀}(n))` realized inside `Fin (s + 1) → RatFunc k` as
`{f ∈ combChart0 C | combTInv C ^ n * f ∈ combChart1 C}`. -/
noncomputable def combSections (C : RationalComb k r s) (n : ℕ) :
    Submodule k (Fin (s + 1) → RatFunc k) where
  carrier := {f | f ∈ combChart0 C ∧ combTInv C ^ n * f ∈ combChart1 C}
  add_mem' {a b} ha hb :=
    ⟨(combChart0 C).add_mem ha.1 hb.1, by rw [mul_add]; exact (combChart1 C).add_mem ha.2 hb.2⟩
  zero_mem' := ⟨(combChart0 C).zero_mem, by rw [mul_zero]; exact (combChart1 C).zero_mem⟩
  smul_mem' c {a} ha :=
    ⟨(combChart0 C).smul_mem ha.1 c, by rw [mul_smul_comm]; exact (combChart1 C).smul_mem ha.2 c⟩

/-- Membership characterization of `combSections C n` via regularity on `U₀` and `U₁` after
twisting by `combTInv C ^ n`. -/
@[simp]
theorem mem_combSections_iff (C : RationalComb k r s) (n : ℕ) (f : Fin (s + 1) → RatFunc k) :
    f ∈ combSections C n ↔ f ∈ combChart0 C ∧ combTInv C ^ n * f ∈ combChart1 C :=
  Iff.rfl

/-- Global section spaces are nested monotonically: `combSections C m ≤ combSections C n`
whenever `m ≤ n`. -/
theorem combSections_mono (C : RationalComb k r s) {m n : ℕ} (hmn : m ≤ n) :
    combSections C m ≤ combSections C n := by
  intro f hf
  refine ⟨hf.1, ?_⟩
  have hpow : combTInv C ^ n * f = combTInv C ^ (n - m) * (combTInv C ^ m * f) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]
  rw [hpow]
  exact (combChart1 C).mul_mem ((combChart1 C).pow_mem (combTInv_mem_combChart1 C) _) hf.2

/-- The product of a degree-`m` global section and a degree-`n` global section lies in
`combSections C (m + n)`. -/
theorem combSections_mul_mem (C : RationalComb k r s) {m n : ℕ} {f g : Fin (s + 1) → RatFunc k}
    (hf : f ∈ combSections C m) (hg : g ∈ combSections C n) :
    f * g ∈ combSections C (m + n) := by
  refine ⟨(combChart0 C).mul_mem hf.1 hg.1, ?_⟩
  have h : combTInv C ^ (m + n) * (f * g) = (combTInv C ^ m * f) * (combTInv C ^ n * g) := by
    rw [pow_add]; ring
  rw [h]
  exact (combChart1 C).mul_mem hf.2 hg.2

/-- Every affine coordinate function `combCoord C j` lies in `combSections C 1`. -/
theorem combCoord_mem_combSections_one (C : RationalComb k r s) (j : Fin (r + 1)) :
    combCoord C j ∈ combSections C 1 := by
  refine ⟨combCoord_mem_combChart0 C j, ?_⟩
  rw [pow_one, combTInv_mul_combCoord]
  exact combCoord1_mem_combChart1 C j

/-- Multiplying a global section in `combSections C n` by `combT C` yields a section in
`combSections C (n + 1)`. -/
theorem combT_mul_mem_combSections (C : RationalComb k r s) {n : ℕ}
    {f : Fin (s + 1) → RatFunc k} (hf : f ∈ combSections C n) :
    combT C * f ∈ combSections C (n + 1) := by
  rw [add_comm n 1]
  exact combSections_mul_mem C (combCoord_mem_combSections_one C (Fin.last r)) hf

/-- Every element of `combChart0 C` has a pole of finite order along `{Xᵣ = 0}`, hence belongs to
`combSections C N` for some `N`. -/
theorem combChart0_exists_mem_combSections (C : RationalComb k r s)
    {f : Fin (s + 1) → RatFunc k} (hf : f ∈ combChart0 C) :
    ∃ N : ℕ, f ∈ combSections C N := by
  have hcomp : ∀ α, ∃ (N : ℕ) (P : k[X]), P.natDegree ≤ N * r ∧
      f α = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compF C α)) ^ N :=
    fun α ↦ hf.1 α
  choose Nα Pα hdegα hα using hcomp
  let N : ℕ := Finset.univ.sup Nα
  refine ⟨N, hf, ?_⟩
  have h1 : ∀ α, (combTInv C ^ N * f) α ∈ compChart1 C α := fun α ↦ by
    have hle : Nα α ≤ N := Finset.le_sup (Finset.mem_univ α)
    have hF0 : algebraMap k[X] (RatFunc k) (compF C α) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (compF_ne_zero C α)
    refine ⟨N, Pα α * (compF C α) ^ (N - Nα α), ?_, ?_⟩
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hpow : ((compF C α) ^ (N - Nα α)).natDegree ≤ (N - Nα α) * r :=
        Polynomial.natDegree_pow_le.trans (by rw [natDegree_compF])
      have hsum : Nα α * r + (N - Nα α) * r = N * r := by
        rw [← add_mul, Nat.add_sub_of_le hle]
      have := hdegα α
      omega
    · simp only [Pi.mul_apply, Pi.pow_apply, combTInv, combCoord1, ← compF_def,
        hα α, map_mul, map_pow, div_pow]
      have hpow : (algebraMap k[X] (RatFunc k) (compF C α)) ^ N =
          (algebraMap k[X] (RatFunc k) (compF C α)) ^ (Nα α) *
            (algebraMap k[X] (RatFunc k) (compF C α)) ^ (N - Nα α) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]
      field_simp [hF0]
  refine ⟨h1, fun h i m ↦ ?_⟩
  have hle_t : Nα i.succ ≤ N := Finset.le_sup (Finset.mem_univ i.succ)
  have hle_s : Nα 0 ≤ N := Finset.le_sup (Finset.mem_univ 0)
  have hF_t : algebraMap k[X] (RatFunc k) (compF C i.succ) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (compF_ne_zero C i.succ)
  have hF_s : algebraMap k[X] (RatFunc k) (compF C 0) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (compF_ne_zero C 0)
  have hform : ∀ α, (combTInv C ^ N * f) α =
      algebraMap k[X] (RatFunc k) (Pα α * (compF C α) ^ (N - Nα α)) /
        (algebraMap k[X] (RatFunc k) (compG C α)) ^ N := fun α ↦ by
    have hle : Nα α ≤ N := Finset.le_sup (Finset.mem_univ α)
    have hF0 : algebraMap k[X] (RatFunc k) (compF C α) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (compF_ne_zero C α)
    simp only [Pi.mul_apply, Pi.pow_apply, combTInv, combCoord1, ← compF_def,
      hα α, map_mul, map_pow, div_pow]
    have hpow : (algebraMap k[X] (RatFunc k) (compF C α)) ^ N =
        (algebraMap k[X] (RatFunc k) (compF C α)) ^ (Nα α) *
          (algebraMap k[X] (RatFunc k) (compF C α)) ^ (N - Nα α) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow]
    field_simp [hF0]
  rw [evalCompChart1_eq C i.succ _ _ ⟨_, h _⟩ N _ (hform i.succ),
    evalCompChart1_eq C 0 _ _ ⟨_, h 0⟩ N _ (hform 0)]
  have hglue := hf.2 hf.1 i m
  rw [evalCompChart0_eq C i.succ _ _ ⟨_, hf.1 _⟩ (Nα i.succ) (Pα i.succ) (hα i.succ),
    evalCompChart0_eq C 0 _ _ ⟨_, hf.1 0⟩ (Nα 0) (Pα 0) (hα 0)] at hglue
  simp only [Polynomial.eval_mul, Polynomial.eval_pow]
  have hFt := compF_eval_tooth_ne_zero C i m
  have hFs := compF_eval_spine_ne_zero C i m
  have hGt := compG_eval_tooth_ne_zero C i m
  have hGs := compG_eval_spine_ne_zero C i m
  have hc := nodeRatio_ne_zero C i m
  have hFrel : (compF C i.succ).eval (C.toothPt i m) =
      nodeRatio C i m * (compF C 0).eval (C.spinePt i m) :=
    compPoly_tooth_eq_nodeRatio_mul_spine C i m 0
  have hGrel : (compG C i.succ).eval (C.toothPt i m) =
      nodeRatio C i m * (compG C 0).eval (C.spinePt i m) :=
    compPoly_tooth_eq_nodeRatio_mul_spine C i m (Fin.last r)
  have hpow_t : ((compF C i.succ).eval (C.toothPt i m)) ^ N =
      ((compF C i.succ).eval (C.toothPt i m)) ^ (Nα i.succ) *
        ((compF C i.succ).eval (C.toothPt i m)) ^ (N - Nα i.succ) := by
    rw [← pow_add, Nat.add_sub_of_le hle_t]
  have hpow_s : ((compF C 0).eval (C.spinePt i m)) ^ N =
      ((compF C 0).eval (C.spinePt i m)) ^ (Nα 0) *
        ((compF C 0).eval (C.spinePt i m)) ^ (N - Nα 0) := by
    rw [← pow_add, Nat.add_sub_of_le hle_s]
  have hratio : ((compF C i.succ).eval (C.toothPt i m) /
      (compG C i.succ).eval (C.toothPt i m)) ^ N =
      ((compF C 0).eval (C.spinePt i m) / (compG C 0).eval (C.spinePt i m)) ^ N := by
    rw [hFrel, hGrel]
    congr 1
    field_simp [hc, hGs]
  have h1' : (Pα i.succ).eval (C.toothPt i m) *
      ((compF C i.succ).eval (C.toothPt i m)) ^ (N - Nα i.succ) /
      ((compG C i.succ).eval (C.toothPt i m)) ^ N =
      ((compF C i.succ).eval (C.toothPt i m) / (compG C i.succ).eval (C.toothPt i m)) ^ N *
        ((Pα i.succ).eval (C.toothPt i m) /
          ((compF C i.succ).eval (C.toothPt i m)) ^ (Nα i.succ)) := by
    rw [div_pow, hpow_t]
    field_simp [hFt, hGt]
  have h2' : (Pα 0).eval (C.spinePt i m) *
      ((compF C 0).eval (C.spinePt i m)) ^ (N - Nα 0) /
      ((compG C 0).eval (C.spinePt i m)) ^ N =
      ((compF C 0).eval (C.spinePt i m) / (compG C 0).eval (C.spinePt i m)) ^ N *
        ((Pα 0).eval (C.spinePt i m) / ((compF C 0).eval (C.spinePt i m)) ^ (Nα 0)) := by
    rw [div_pow, hpow_s]
    field_simp [hFs, hGs]
  rw [h1', h2', hratio, hglue]

/-- Every element of `combChart1 C` becomes a global section of `𝒪(N)` after multiplying by
`combT C ^ N` for sufficiently large `N`. -/
theorem combChart1_exists_pow_mul_mem_combSections (C : RationalComb k r s)
    {g : Fin (s + 1) → RatFunc k} (hg : g ∈ combChart1 C) :
    ∃ N : ℕ, combT C ^ N * g ∈ combSections C N := by
  have hcomp : ∀ α, ∃ (N : ℕ) (P : k[X]), P.natDegree ≤ N * r ∧
      g α = algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) (compG C α)) ^ N :=
    fun α ↦ hg.1 α
  choose Nα Pα hdegα hα using hcomp
  let N : ℕ := Finset.univ.sup Nα
  refine ⟨N, ?_, ?_⟩
  · have hform : ∀ α, (combT C ^ N * g) α =
        algebraMap k[X] (RatFunc k) (Pα α * (compG C α) ^ (N - Nα α)) /
          (algebraMap k[X] (RatFunc k) (compF C α)) ^ N := fun α ↦ by
      have hle : Nα α ≤ N := Finset.le_sup (Finset.mem_univ α)
      have hG0 : algebraMap k[X] (RatFunc k) (compG C α) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (compG_ne_zero C α)
      simp only [Pi.mul_apply, Pi.pow_apply, combT, combCoord, ← compG_def,
        hα α, map_mul, map_pow, div_pow]
      have hpow : (algebraMap k[X] (RatFunc k) (compG C α)) ^ N =
          (algebraMap k[X] (RatFunc k) (compG C α)) ^ (Nα α) *
            (algebraMap k[X] (RatFunc k) (compG C α)) ^ (N - Nα α) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]
      field_simp [hG0]
    have h0 : ∀ α, (combT C ^ N * g) α ∈ compChart0 C α := fun α ↦ by
      have hle : Nα α ≤ N := Finset.le_sup (Finset.mem_univ α)
      refine ⟨N, Pα α * (compG C α) ^ (N - Nα α), ?_, hform α⟩
      refine Polynomial.natDegree_mul_le.trans ?_
      have hpow : ((compG C α) ^ (N - Nα α)).natDegree ≤ (N - Nα α) * r :=
        Polynomial.natDegree_pow_le.trans (by rw [natDegree_compG])
      have hsum : Nα α * r + (N - Nα α) * r = N * r := by
        rw [← add_mul, Nat.add_sub_of_le hle]
      have := hdegα α
      omega
    refine ⟨h0, fun h i m ↦ ?_⟩
    have hle_t : Nα i.succ ≤ N := Finset.le_sup (Finset.mem_univ i.succ)
    have hle_s : Nα 0 ≤ N := Finset.le_sup (Finset.mem_univ 0)
    rw [evalCompChart0_eq C i.succ _ _ ⟨_, h _⟩ N _ (hform i.succ),
      evalCompChart0_eq C 0 _ _ ⟨_, h 0⟩ N _ (hform 0)]
    have hglue := hg.2 hg.1 i m
    rw [evalCompChart1_eq C i.succ _ _ ⟨_, hg.1 _⟩ (Nα i.succ) (Pα i.succ) (hα i.succ),
      evalCompChart1_eq C 0 _ _ ⟨_, hg.1 0⟩ (Nα 0) (Pα 0) (hα 0)] at hglue
    simp only [Polynomial.eval_mul, Polynomial.eval_pow]
    have hFt := compF_eval_tooth_ne_zero C i m
    have hFs := compF_eval_spine_ne_zero C i m
    have hGt := compG_eval_tooth_ne_zero C i m
    have hGs := compG_eval_spine_ne_zero C i m
    have hc := nodeRatio_ne_zero C i m
    have hFrel : (compF C i.succ).eval (C.toothPt i m) =
        nodeRatio C i m * (compF C 0).eval (C.spinePt i m) :=
      compPoly_tooth_eq_nodeRatio_mul_spine C i m 0
    have hGrel : (compG C i.succ).eval (C.toothPt i m) =
        nodeRatio C i m * (compG C 0).eval (C.spinePt i m) :=
      compPoly_tooth_eq_nodeRatio_mul_spine C i m (Fin.last r)
    have hpow_t : ((compG C i.succ).eval (C.toothPt i m)) ^ N =
        ((compG C i.succ).eval (C.toothPt i m)) ^ (Nα i.succ) *
          ((compG C i.succ).eval (C.toothPt i m)) ^ (N - Nα i.succ) := by
      rw [← pow_add, Nat.add_sub_of_le hle_t]
    have hpow_s : ((compG C 0).eval (C.spinePt i m)) ^ N =
        ((compG C 0).eval (C.spinePt i m)) ^ (Nα 0) *
          ((compG C 0).eval (C.spinePt i m)) ^ (N - Nα 0) := by
      rw [← pow_add, Nat.add_sub_of_le hle_s]
    have hratio : ((compG C i.succ).eval (C.toothPt i m) /
        (compF C i.succ).eval (C.toothPt i m)) ^ N =
        ((compG C 0).eval (C.spinePt i m) / (compF C 0).eval (C.spinePt i m)) ^ N := by
      rw [hFrel, hGrel]
      congr 1
      field_simp [hc, hFs]
    have h1' : (Pα i.succ).eval (C.toothPt i m) *
        ((compG C i.succ).eval (C.toothPt i m)) ^ (N - Nα i.succ) /
        ((compF C i.succ).eval (C.toothPt i m)) ^ N =
        ((compG C i.succ).eval (C.toothPt i m) / (compF C i.succ).eval (C.toothPt i m)) ^ N *
          ((Pα i.succ).eval (C.toothPt i m) /
            ((compG C i.succ).eval (C.toothPt i m)) ^ (Nα i.succ)) := by
      rw [div_pow, hpow_t]
      field_simp [hFt, hGt]
    have h2' : (Pα 0).eval (C.spinePt i m) *
        ((compG C 0).eval (C.spinePt i m)) ^ (N - Nα 0) /
        ((compF C 0).eval (C.spinePt i m)) ^ N =
        ((compG C 0).eval (C.spinePt i m) / (compF C 0).eval (C.spinePt i m)) ^ N *
          ((Pα 0).eval (C.spinePt i m) / ((compG C 0).eval (C.spinePt i m)) ^ (Nα 0)) := by
      rw [div_pow, hpow_s]
      field_simp [hFs, hGs]
    rw [h1', h2', hratio, hglue]
  · have hmul : combTInv C ^ N * (combT C ^ N * g) = g := by
      rw [← mul_assoc, ← mul_pow, combTInv_mul_combT, one_pow, one_mul]
    rwa [hmul]

/-- Fundamental intersection identity: `H⁰(𝒪(n)) ∩ t · H⁰(𝒪(n)) = t · H⁰(𝒪(n - 1))` for `n ≥ 1`. -/
theorem combSections_inf_mul_combT (C : RationalComb k r s) {n : ℕ} (hn : 1 ≤ n) :
    combSections C n ⊓ Submodule.map (LinearMap.mulLeft k (combT C)) (combSections C n) =
      Submodule.map (LinearMap.mulLeft k (combT C)) (combSections C (n - 1)) := by
  ext f
  simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mulLeft_apply, mem_combSections_iff]
  constructor
  · rintro ⟨⟨_, hf1⟩, ⟨g, ⟨hg0, _⟩, rfl⟩⟩
    refine ⟨g, ⟨hg0, ?_⟩, rfl⟩
    have hpow : combTInv C ^ (n - 1) * g = combTInv C ^ n * (combT C * g) := by
      have h1 : combTInv C ^ n = combTInv C ^ (n - 1) * combTInv C := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [h1, mul_assoc, ← mul_assoc (combTInv C), combTInv_mul_combT, one_mul]
    rw [hpow]
    exact hf1
  · rintro ⟨g, hg, rfl⟩
    have h1 : combT C * g ∈ combSections C n := by
      have := combT_mul_mem_combSections C hg
      rwa [Nat.sub_add_cancel hn] at this
    exact ⟨h1, ⟨g, combSections_mono C (Nat.sub_le n 1) hg, rfl⟩⟩

end CombCoordinateRings

end AlgebraicGeometry
