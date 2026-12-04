module

public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups.PolyhedralTower
public import PaperLib.RepresentationTheory.SU2.FiniteSubgroups.SpherePoles

import PaperLib.GroupTheory.SpecificGroups.Quaternion

/-!
# Dihedral, Tetrahedral, and Octahedral Orbit Classification in $\mathrm{SO}(3, \mathbb{R})$

This module proves the first three non-cyclic branches of the finite subgroup classification
for `Matrix.specialOrthogonalGroup (Fin 3) ℝ` via sphere orbit geometry:

1. **Orbit conjugation and stabilizer helpers**:
   `TauCeti.SU2.so3_conj_smul_mem_orbit`, `TauCeti.SU2.so3_stabilizer_ne_one_not_fixes_of_ne_pm`,
   `TauCeti.SU2.so3_free_stabilizer_orbit_card_eq`, `TauCeti.SU2.so3_inner_orbit_sum_zero`.
2. **Dihedral case** (`TauCeti.SU2.so3_conj_dihedral_of_two_orbit`):
   an orbit of size $2$ with stabilizer of order $m \ge 2$ forces $|H| = 2m$ and
   $\mathrm{SO}(3)$-conjugacy to `TauCeti.SU2.so3DihedralSubgroup m`.
3. **Tetrahedral case** (`TauCeti.SU2.so3_conj_tetrahedral_of_four_orbit`):
   an orbit of size $4$ with stabilizer of order $3$ forces $|H| = 12$ and
   $\mathrm{SO}(3)$-conjugacy to `TauCeti.SU2.so3TetrahedralSubgroup`.
4. **Octahedral case** (`TauCeti.SU2.so3_conj_octahedral_of_six_orbit`):
   an orbit of size $6$ with stabilizer of order $4$ forces $|H| = 24$ and
   $\mathrm{SO}(3)$-conjugacy to `TauCeti.SU2.so3OctahedralSubgroup`.

## Main declarations

* `TauCeti.SU2.octUnit`, `TauCeti.SU2.inner_octUnit`
* `TauCeti.SU2.so3_conj_dihedral_of_two_orbit`
* `TauCeti.SU2.so3_conj_tetrahedral_of_four_orbit`
* `TauCeti.SU2.so3_conj_octahedral_of_six_orbit`
-/

public section

open Matrix
open scoped Real InnerProductSpace TauCeti.SU2

namespace TauCeti.SU2

/-! ### 1. Orbit Conjugation and Stabilizer Helpers -/

section PolyhedralHelpers

theorem so3_finite_map_conj {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    (u : specialOrthogonalGroup (Fin 3) ℝ) :
    Finite (H.map (MulAut.conj u).toMonoidHom) :=
  Finite.of_equiv H (Subgroup.equivMapOfInjective H _ (MulAut.conj u).injective).toEquiv

theorem so3_natCard_map_conj {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    (u : specialOrthogonalGroup (Fin 3) ℝ) :
    Nat.card (H.map (MulAut.conj u).toMonoidHom) = Nat.card H :=
  (Nat.card_congr (Subgroup.equivMapOfInjective H _ (MulAut.conj u).injective).toEquiv).symm

theorem so3_conj_smul_mem_orbit {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    (u : specialOrthogonalGroup (Fin 3) ℝ) (v x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    u • x ∈ MulAction.orbit (H.map (MulAut.conj u).toMonoidHom) (u • v) ↔
      x ∈ MulAction.orbit H v := by
  constructor
  · rintro ⟨⟨_, h, hh, rfl⟩, hux⟩
    refine ⟨⟨h, hh⟩, ?_⟩
    change (u * h * u⁻¹) • (u • v) = u • x at hux
    rw [mul_smul, mul_smul, inv_smul_smul] at hux
    have := congrArg (u⁻¹ • ·) hux
    simpa [← mul_smul] using this
  · rintro ⟨⟨h, hh⟩, rfl⟩
    refine ⟨⟨MulAut.conj u h, ⟨h, hh, rfl⟩⟩, ?_⟩
    change (u * h * u⁻¹) • (u • v) = u • (h • v)
    rw [mul_smul, mul_smul, inv_smul_smul]

theorem so3_stabilizer_ne_one_not_fixes_of_ne_pm
    {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    {v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hw : w ≠ v) (hnw : w ≠ -v) {h : MulAction.stabilizer H v} (hh1 : h ≠ 1) :
    (h.1 : specialOrthogonalGroup (Fin 3) ℝ) • w ≠ w := by
  intro hfix
  have h1 : (h.1 : specialOrthogonalGroup (Fin 3) ℝ) ≠ 1 := fun h0 ↦
    hh1 (Subtype.ext (Subtype.ext h0))
  obtain ⟨p, hp⟩ := exists_antipodal_fixed_of_ne_one h1
  have hv : v = p ∨ v = -p := (hp v).mp h.2
  have hw' : w = p ∨ w = -p := (hp w).mp hfix
  rcases hv with rfl | rfl <;> rcases hw' with hwe | hwe
  · exact hw hwe
  · exact hnw hwe
  · exact hnw (by rw [hwe, neg_neg])
  · exact hw hwe

/-- Conjugating a subgroup `H ≤ SO(3)` by `u` identifies the stabilizer of `v` with the
stabilizer of `u • v`. -/
noncomputable def so3StabilizerMapConjEquiv {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    (u : specialOrthogonalGroup (Fin 3) ℝ) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    MulAction.stabilizer H v ≃*
      MulAction.stabilizer (H.map (MulAut.conj u).toMonoidHom) (u • v) where
  toFun h := ⟨⟨MulAut.conj u h.1, ⟨h.1, h.1.2, rfl⟩⟩, by
    change (u * h.1.1 * u⁻¹) • (u • v) = u • v
    rw [mul_smul, mul_smul, inv_smul_smul, show h.1.1 • v = v from h.2]⟩
  invFun s := ⟨⟨u⁻¹ * s.1.1 * u, by
    obtain ⟨h, hh, hs⟩ := s.1.2
    have heq : u⁻¹ * s.1.1 * u = h := by
      rw [← hs, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    exact heq ▸ hh⟩, by
    change (u⁻¹ * s.1.1 * u) • v = v
    rw [mul_smul, mul_smul, show s.1.1 • (u • v) = u • v from s.2, inv_smul_smul]⟩
  left_inv h := Subtype.ext (Subtype.ext (by
    change u⁻¹ * (u * h.1.1 * u⁻¹) * u = h.1.1; group))
  right_inv s := Subtype.ext (Subtype.ext (by
    change u * (u⁻¹ * s.1.1 * u) * u⁻¹ = s.1.1; group))
  map_mul' a b := Subtype.ext (Subtype.ext (by
    dsimp only; simp only [MulAut.conj_apply]
    change u * (a.1.1 * b.1.1) * u⁻¹ = (u * a.1.1 * u⁻¹) * (u * b.1.1 * u⁻¹); group))

theorem so3_free_stabilizer_orbit_card_eq
    {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    {v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hfree : ∀ h : MulAction.stabilizer H v, h ≠ 1 →
      (h.1 : specialOrthogonalGroup (Fin 3) ℝ) • w ≠ w) :
    Nat.card (MulAction.orbit (MulAction.stabilizer H v) w) =
      Nat.card (MulAction.stabilizer H v) := by
  let _ := Fintype.ofFinite (MulAction.stabilizer H v)
  let f : MulAction.stabilizer H v → MulAction.orbit (MulAction.stabilizer H v) w :=
    fun h ↦ ⟨h • w, h, rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun h₁ h₂ heq ↦ ?_, fun ⟨_, h, rfl⟩ ↦ ⟨h, rfl⟩⟩
    have hsm : (h₁⁻¹ * h₂ : MulAction.stabilizer H v).1 • w = w := by
      have h' : h₁ • w = h₂ • w := congrArg Subtype.val heq
      change (h₁.1.1⁻¹ * h₂.1.1) • w = w
      rw [mul_smul]
      have h1' : h₁.1.1 • w = h₂.1.1 • w := h'
      rw [← h1', inv_smul_smul]
    by_contra hne
    have hne1 : h₁⁻¹ * h₂ ≠ 1 := fun h0 ↦ hne (eq_of_inv_mul_eq_one h0)
    exact hfree (h₁⁻¹ * h₂) hne1 hsm
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private lemma sphere_inner_self (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]

private lemma sphere_inner_neg_self (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 3)), (-x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)⟫_ℝ =
      -1 := by
  change ⟪(x : EuclideanSpace ℝ (Fin 3)), -(x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1
  rw [inner_neg_right, sphere_inner_self]

theorem so3_stabilizer_inv_smul {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : MulAction.stabilizer H v) :
    h.1.1⁻¹ • v = v := by
  have h2 : h.1.1 • v = v := h.2
  have h3 := congrArg (h.1.1⁻¹ • ·) h2
  rw [inv_smul_smul] at h3
  exact h3.symm

theorem so3_stabilizer_smul_ne {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    {v x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : MulAction.stabilizer H v) (hx : x ≠ v) : h.1.1 • x ≠ v := fun heq ↦ hx (by
  have h1 := congrArg (h.1.1⁻¹ • ·) heq
  rw [inv_smul_smul, so3_stabilizer_inv_smul h] at h1
  exact h1)

theorem so3_stabilizer_smul_ne_neg {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    {v x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : MulAction.stabilizer H v) (hx : x ≠ -v) : h.1.1 • x ≠ -v := fun heq ↦ hx (by
  have h1 := congrArg (h.1.1⁻¹ • ·) heq
  rw [inv_smul_smul, so3_smul_neg_sphere, so3_stabilizer_inv_smul h] at h1
  exact h1)

theorem inner_so3_smul_left (R : specialOrthogonalGroup (Fin 3) ℝ)
    (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ⟪((R • a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
        EuclideanSpace ℝ (Fin 3)), (b : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(a : EuclideanSpace ℝ (Fin 3)),
        ((R⁻¹ • b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  calc ⟪((R • a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)), (b : EuclideanSpace ℝ (Fin 3))⟫_ℝ
      = ⟪((R • a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
          EuclideanSpace ℝ (Fin 3)),
          ((R • (R⁻¹ • b) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3))⟫_ℝ := by rw [smul_inv_smul]
    _ = ⟪(a : EuclideanSpace ℝ (Fin 3)),
          ((R⁻¹ • b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
            EuclideanSpace ℝ (Fin 3))⟫_ℝ := inner_so3_smul_sphere R a (R⁻¹ • b)

private lemma stab_orbit_surj_of_card_eq
    {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Prop}
    (hP_stab : ∀ (h : MulAction.stabilizer H v)
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), P x → P (h.1.1 • x))
    (w₁ : MulAction.orbit H v) (hw₁ : P w₁.1)
    (hfree : ∀ h : MulAction.stabilizer H v, h ≠ 1 → h.1.1 • w₁.1 ≠ w₁.1)
    (hcard_eq : Nat.card {x : MulAction.orbit H v // P x.1} =
      Nat.card (MulAction.stabilizer H v))
    (w₂ : MulAction.orbit H v) (hw₂ : P w₂.1) :
    ∃ h : MulAction.stabilizer H v, h.1.1 • w₁.1 = w₂.1 := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbit H v)
  let _ := Fintype.ofFinite (MulAction.stabilizer H v)
  have hfinO : Finite (MulAction.orbit (MulAction.stabilizer H v) w₁.1) :=
    Finite.of_surjective (fun h : MulAction.stabilizer H v ↦ ⟨h • w₁.1, h, rfl⟩)
      fun ⟨_, h, rfl⟩ ↦ ⟨h, rfl⟩
  let _ := Fintype.ofFinite (MulAction.orbit (MulAction.stabilizer H v) w₁.1)
  let f : MulAction.orbit (MulAction.stabilizer H v) w₁.1 →
      {x : MulAction.orbit H v // P x.1} := fun x ↦
    ⟨⟨x.1, by
        let h := x.2.choose
        have hh : h.1.1 • w₁.1 = x.1 := x.2.choose_spec
        obtain ⟨g, hg⟩ := w₁.2
        have hg' : g.1 • v = w₁.1 := hg
        exact ⟨h.1 * g, by
          change (h.1.1 * g.1) • v = x.1; rw [mul_smul, hg', hh]⟩⟩,
      by
        have hP' : P (x.2.choose.1.1 • w₁.1) := hP_stab x.2.choose w₁.1 hw₁
        have hh : x.2.choose.1.1 • w₁.1 = x.1 := x.2.choose_spec
        rwa [hh] at hP'⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun y : {x : MulAction.orbit H v // P x.1} ↦ y.1.1) h)
  have hcard : Fintype.card (MulAction.orbit (MulAction.stabilizer H v) w₁.1) =
      Fintype.card {x : MulAction.orbit H v // P x.1} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      so3_free_stabilizer_orbit_card_eq hfree, hcard_eq]
  obtain ⟨y, hy⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2 ⟨w₂, hw₂⟩
  exact ⟨y.2.choose, y.2.choose_spec.trans
    (congrArg (fun z : {x : MulAction.orbit H v // P x.1} ↦ z.1.1) hy)⟩

theorem natCard_orbit_map_conj {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)}
    (g : specialOrthogonalGroup (Fin 3) ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nat.card (MulAction.orbit (H.map (MulAut.conj g).toMonoidHom) (g • v)) =
      Nat.card (MulAction.orbit H v) := by
  let e : MulAction.orbit H v ≃
      MulAction.orbit (H.map (MulAut.conj g).toMonoidHom) (g • v) :=
    { toFun := fun x ↦ ⟨g • x.1, (so3_conj_smul_mem_orbit g v x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨g⁻¹ • y.1, (so3_conj_smul_mem_orbit g v (g⁻¹ • y.1)).mp (by
        rw [smul_inv_smul]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (inv_smul_smul g x.1)
      right_inv := fun y ↦ Subtype.ext (smul_inv_smul g y.1) }
  exact (Nat.card_congr e).symm

theorem range_eq_orbit_of_card_eq {ι : Type*} [Fintype ι]
    {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    {u : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {v₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (horb_sub : ∀ x ∈ MulAction.orbit H v₀, x ∈ Set.range u)
    (hcard : Nat.card (MulAction.orbit H v₀) = Fintype.card ι) (i : ι) :
    u i ∈ MulAction.orbit H v₀ := by
  let _ : Finite (MulAction.orbit H v₀) :=
    Finite.of_surjective (fun g : H ↦ ⟨g • v₀, g, rfl⟩) fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩
  let _ := Fintype.ofFinite (MulAction.orbit H v₀)
  let f : MulAction.orbit H v₀ → ι := fun x ↦ (horb_sub x.1 x.2).choose
  have hinj : Function.Injective f := fun x₁ x₂ heq ↦ by
    have h1 := (horb_sub x₁.1 x₁.2).choose_spec
    have h2 := (horb_sub x₂.1 x₂.2).choose_spec
    change u (f x₁) = x₁.1 at h1; change u (f x₂) = x₂.1 at h2
    rw [heq] at h1; exact Subtype.ext (h1.symm.trans h2)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
      rwa [← Nat.card_eq_fintype_card]⟩
  obtain ⟨x, hx⟩ := hbij.2 i
  have hx' := (horb_sub x.1 x.2).choose_spec
  change u (f x) = x.1 at hx'
  rw [hx] at hx'; exact hx'.symm ▸ x.2

private lemma card_orbit_ne {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Nat.card {x : MulAction.orbit H v // x.1 ≠ v} + 1 = Nat.card (MulAction.orbit H v) := by
  let _ : Finite (MulAction.orbit H v) :=
    Finite.of_surjective (fun g : H ↦ ⟨g • v, g, rfl⟩) fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩
  let _ : Finite {x : MulAction.orbit H v // x.1 ≠ v} := Subtype.finite
  let v₀ : MulAction.orbit H v := ⟨v, MulAction.mem_orbit_self v⟩
  let f : {x : MulAction.orbit H v // x.1 ≠ v} ⊕ Unit → MulAction.orbit H v :=
    Sum.elim (fun x ↦ x.1) (fun _ ↦ v₀)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (⟨a, ha⟩ | ⟨⟩) (⟨b, hb⟩ | ⟨⟩) heq
      · exact congrArg Sum.inl (Subtype.ext heq)
      · exact absurd (congrArg Subtype.val heq) ha
      · exact absurd (congrArg Subtype.val heq).symm hb
      · rfl
    · intro x
      by_cases hx : x.1 = v
      · exact ⟨Sum.inr (), Subtype.ext hx.symm⟩
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hc
  exact hc

private lemma card_orbit_ne_pm {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hneg : -v ∈ MulAction.orbit H v) :
    Nat.card {x : MulAction.orbit H v // x.1 ≠ v ∧ x.1 ≠ -v} + 2 =
      Nat.card (MulAction.orbit H v) := by
  let _ : Finite (MulAction.orbit H v) :=
    Finite.of_surjective (fun g : H ↦ ⟨g • v, g, rfl⟩) fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩
  let _ : Finite {x : MulAction.orbit H v // x.1 ≠ v ∧ x.1 ≠ -v} := Subtype.finite
  let v₀ : MulAction.orbit H v := ⟨v, MulAction.mem_orbit_self v⟩
  let nv₀ : MulAction.orbit H v := ⟨-v, hneg⟩
  let f : {x : MulAction.orbit H v // x.1 ≠ v ∧ x.1 ≠ -v} ⊕ Bool → MulAction.orbit H v :=
    Sum.elim (fun x ↦ x.1) (fun b ↦ if b then v₀ else nv₀)
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (⟨a, ha1, ha2⟩ | b₁) (⟨b, hb1, hb2⟩ | b₂) heq
      · exact congrArg Sum.inl (Subtype.ext heq)
      · cases b₂
        · exact absurd (congrArg Subtype.val heq) ha2
        · exact absurd (congrArg Subtype.val heq) ha1
      · cases b₁
        · exact absurd (congrArg Subtype.val heq).symm hb2
        · exact absurd (congrArg Subtype.val heq).symm hb1
      · cases b₁ <;> cases b₂
        · rfl
        · exact absurd (congrArg Subtype.val heq).symm (sphere_ne_neg v)
        · exact absurd (congrArg Subtype.val heq) (sphere_ne_neg v)
        · rfl
    · intro x
      by_cases hx1 : x.1 = v
      · exact ⟨Sum.inr true, Subtype.ext hx1.symm⟩
      · by_cases hx2 : x.1 = -v
        · exact ⟨Sum.inr false, Subtype.ext hx2.symm⟩
        · exact ⟨Sum.inl ⟨x, hx1, hx2⟩, rfl⟩
  have hc := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hc
  exact hc

theorem neg_mem_orbit_of_not_dvd {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {k s : ℕ}
    (hOrb : Nat.card (MulAction.orbit H v) = k + 1)
    (hStab : Nat.card (MulAction.stabilizer H v) = s) (hndvd : ¬ s ∣ k) :
    -v ∈ MulAction.orbit H v := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (MulAction.orbit H v)
  let _ := Fintype.ofFinite (MulAction.stabilizer H v)
  by_contra hno_neg
  let T := {x : MulAction.orbit H v // x.1 ≠ v}
  have hTk : Fintype.card T = k := by
    have hc := card_orbit_ne (H := H) v
    rw [hOrb, Nat.card_eq_fintype_card (α := T)] at hc
    omega
  let _ : MulAction (MulAction.stabilizer H v) T :=
    { smul := fun h ⟨x, hx⟩ ↦ ⟨⟨h.1.1 • x.1, by
          obtain ⟨g, hg⟩ := x.2
          have hg' : g.1 • v = x.1 := hg
          exact ⟨h.1 * g, by change (h.1.1 * g.1) • v = h.1.1 • x.1; rw [mul_smul, hg']⟩⟩,
        so3_stabilizer_smul_ne h hx⟩
      one_smul := fun ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext (one_smul _ _))
      mul_smul := fun _ _ ⟨_, _⟩ ↦ Subtype.ext (Subtype.ext (mul_smul _ _ _)) }
  have hsum : Fintype.card T = ∑ ω : Quotient (MulAction.orbitRel (MulAction.stabilizer H v) T),
      s := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (MulAction.orbitRel (MulAction.stabilizer H v) T))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have horb_c : (Finset.univ.filter fun x : T ↦
        Quotient.mk (MulAction.orbitRel (MulAction.stabilizer H v) T) x = ω).card =
        Nat.card (MulAction.orbit (MulAction.stabilizer H v) ω.out.1.1) := by
      let f : {x : T // Quotient.mk (MulAction.orbitRel (MulAction.stabilizer H v) T) x = ω} ≃
          MulAction.orbit (MulAction.stabilizer H v) ω.out.1.1 :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1.1, by
            obtain ⟨h, hh⟩ := Quotient.exact (hx.trans (Quotient.out_eq ω).symm)
            exact ⟨h, congrArg (Subtype.val ∘ Subtype.val) hh⟩⟩
          invFun := fun y ↦ ⟨⟨⟨y.1, by
                let h := y.2.choose
                have hy : h.1.1 • ω.out.1.1 = y.1 := y.2.choose_spec
                obtain ⟨g, hg⟩ := ω.out.1.2
                have hg' : g.1 • v = ω.out.1.1 := hg
                exact ⟨h.1 * g, by
                  change (h.1.1 * g.1) • v = y.1; rw [mul_smul, hg', hy]⟩⟩,
              fun heq ↦ ω.out.2 (by
                let h := y.2.choose
                have hy : h.1.1 • ω.out.1.1 = y.1 := y.2.choose_spec
                have := congrArg (h.1.1⁻¹ • ·) (hy.trans heq)
                rwa [inv_smul_smul, so3_stabilizer_inv_smul h] at this)⟩,
            (Quotient.eq.mpr (⟨y.2.choose, Subtype.ext (Subtype.ext y.2.choose_spec)⟩ :
              MulAction.orbitRel (MulAction.stabilizer H v) T _ ω.out)).trans
              (Quotient.out_eq ω)⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hfinO : Finite (MulAction.orbit (MulAction.stabilizer H v) ω.out.1.1) :=
        Finite.of_surjective (fun h : MulAction.stabilizer H v ↦ ⟨h • ω.out.1.1, h, rfl⟩)
          fun ⟨_, h, rfl⟩ ↦ ⟨h, rfl⟩
      let _ := Fintype.ofFinite (MulAction.orbit (MulAction.stabilizer H v) ω.out.1.1)
      rw [← Fintype.card_coe]
      refine (Fintype.card_congr ?_).trans (by rw [Nat.card_eq_fintype_card])
      refine Equiv.trans (Equiv.subtypeEquivRight fun _ ↦ ?_) f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [horb_c, so3_free_stabilizer_orbit_card_eq fun h hh1 ↦
      so3_stabilizer_ne_one_not_fixes_of_ne_pm ω.out.2 (fun hn ↦ hno_neg (hn ▸ ω.out.1.2)) hh1,
      hStab]
  rw [Finset.sum_const, smul_eq_mul, hTk] at hsum
  exact hndvd ⟨_, hsum.trans (mul_comm _ _)⟩

theorem so3_inner_orbit_sum_zero {H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)} [Finite H]
    (hfix : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p ≠ p)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    [Fintype (MulAction.orbit H v)] :
    ∑ x : MulAction.orbit H v,
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
  have h0 := orbit_sum_eq_zero_of_no_fixed_pole H hfix v
  dsimp only at h0
  have h0' : ∑ x : MulAction.orbit H v, (x.1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    convert h0
  have hin : ⟪(v : EuclideanSpace ℝ (Fin 3)),
      ∑ x : MulAction.orbit H v, (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    rw [h0', inner_zero_right]
  rwa [inner_sum] at hin

end PolyhedralHelpers

/-! ### 2. Case A: Dihedral Subgroups (`Dₘ`, `|H| = 2m`) -/

section CaseDihedral

private lemma torusHom_mul_weylElement_inv_eq (z : Circle) :
    torusHom z * weylElement⁻¹ = weylElement⁻¹ * torusHom z⁻¹ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_torusHom, coe_torusHom,
    coe_weylElement_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, torusMatrix_apply_zero_zero,
      torusMatrix_apply_zero_one, torusMatrix_apply_one_zero, torusMatrix_apply_one_one]

private lemma toSO3_weylElement_inv_eq_unitJ :
    toSO3 weylElement⁻¹ = toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup Quaternion.unitJ) := by
  congr 1; apply Subtype.ext
  rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, Quaternion.coe_unitJ,
    coe_weylElement_inv_eq_toComplexMatrix]

private lemma toSO3_weylElement_inv_mulVec (x : Fin 3 → ℝ) :
    (toSO3 weylElement⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = ![-x 0, x 1, -x 2] := by
  rw [toSO3_weylElement_inv_eq_unitJ]
  apply quatOfVec3_injective; rw [quatOfVec3_toSO3_mulVec]; ext <;> simp

/-- **Dihedral branch of `SO(3)` classification**: if `H ≤ SO(3, ℝ)` has no fixed pole and
has an orbit of size `2` with stabilizer of size `m ≥ 2` (`|H| = 2m`), then `H` is
`SO(3, ℝ)`-conjugate to `so3DihedralSubgroup m`. -/
theorem so3_conj_dihedral_of_two_orbit
    (H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite H]
    (hfix : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p ≠ p)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ} (hm : 2 ≤ m)
    (hHm : Nat.card H = 2 * m)
    (hOrb : Nat.card (MulAction.orbit H v) = 2)
    (hStab : Nat.card (MulAction.stabilizer H v) = m) :
    ∃ (u : specialOrthogonalGroup (Fin 3) ℝ),
      let _ : NeZero m := ⟨by omega⟩
      H.map (MulAut.conj u).toMonoidHom = so3DihedralSubgroup m := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hneg_mem : -v ∈ MulAction.orbit H v := by
    let _ := Fintype.ofFinite (MulAction.orbit H v)
    have hsum := orbit_sum_eq_zero_of_no_fixed_pole H hfix v
    let v₀ : MulAction.orbit H v := ⟨v, MulAction.mem_orbit_self v⟩
    have herase : (Finset.univ.erase v₀ : Finset (MulAction.orbit H v)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hOrb]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
    have hsplit : Finset.univ = insert v₀ {w} := by
      rw [← hw, Finset.insert_erase (Finset.mem_univ v₀)]
    have hne : v₀ ≠ w := fun heq ↦ by
      have hmem : v₀ ∈ (Finset.univ.erase v₀ : Finset (MulAction.orbit H v)) := by
        rw [hw, heq]; exact Finset.mem_singleton_self _
      exact Finset.notMem_erase _ _ hmem
    dsimp only at hsum
    rw [hsplit, Finset.sum_insert (by simp [hne]), Finset.sum_singleton] at hsum
    have hw_eq : (w.1 : EuclideanSpace ℝ (Fin 3)) = -(v : EuclideanSpace ℝ (Fin 3)) :=
      eq_neg_of_add_eq_zero_right hsum
    exact (Subtype.ext hw_eq : w.1 = -v) ▸ w.2
  obtain ⟨u₁, hu₁⟩ := exists_so3_smul_eq v sphereE2
  let H₁ := H.map (MulAut.conj u₁).toMonoidHom
  have hfin₁ : Finite H₁ := so3_finite_map_conj u₁
  have hcard₁ : Nat.card H₁ = 2 * m := by rw [so3_natCard_map_conj, hHm]
  have hneg_mem₁ : -sphereE2 ∈ MulAction.orbit H₁ sphereE2 := by
    rw [← hu₁, ← so3_smul_neg_sphere, so3_conj_smul_mem_orbit]
    exact hneg_mem
  obtain ⟨s, hs_eq⟩ := hneg_mem₁
  let S₁ : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
    H₁ ⊓ (embedSO2.comp circleToSO2.toMonoidHom).range
  have hfinS₁ : Finite S₁ :=
    Finite.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)
  have hS₁_card : Nat.card S₁ = m := by
    let e₁ := so3StabilizerMapConjEquiv (H := H) u₁ v
    rw [hu₁] at e₁
    let e₂ : MulAction.stabilizer H₁ sphereE2 ≃* S₁ :=
      { toFun := fun h ↦ ⟨h.1.1, h.1.2, mem_stabilizer_sphereE2_iff.mp h.2⟩
        invFun := fun h ↦ ⟨⟨h.1, h.2.1⟩, mem_stabilizer_sphereE2_iff.mpr h.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    rw [← Nat.card_congr (e₁.trans e₂).toEquiv, hStab]
  have hS₁_eq : S₁ = so3CyclicSubgroup m :=
    eq_so3CyclicSubgroup_of_le_stabilizer_sphereE2 S₁ inf_le_right hS₁_card
  let W₀ : specialOrthogonalGroup (Fin 3) ℝ := toSO3 weylElement⁻¹
  have hW₀_e2 : W₀ • (-sphereE2) = sphereE2 := by
    apply Subtype.ext; ext i
    rw [coe_so3_smul_sphere]
    have hmul : (W₀ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (-sphereE2 : EuclideanSpace ℝ (Fin 3)).ofLp =
        (sphereE2 : EuclideanSpace ℝ (Fin 3)).ofLp := by
      rw [toSO3_weylElement_inv_mulVec]
      ext k; fin_cases k <;> simp
    exact congrFun hmul i
  have hWs : (W₀ * s.1) • sphereE2 = sphereE2 := by
    rw [mul_smul, show s.1 • sphereE2 = -sphereE2 from hs_eq, hW₀_e2]
  obtain ⟨z, hz⟩ := mem_stabilizer_sphereE2_iff.mp hWs
  let θ : ℝ := Complex.arg z
  let w : Circle := Circle.exp (-θ / 4)
  let u₂ : specialOrthogonalGroup (Fin 3) ℝ := toSO3 (torusHom w)
  have hu₂_eq : u₂ = embedSO2 (circleToSO2 (Circle.exp (θ / 2))) := by
    rw [show u₂ = toSO3 (torusHom w) from rfl, toSO3_torusHom_eq_embedSO2]
    congr 2; ext
    rw [Circle.coe_inv_eq_conj, show ((w ^ 2 : Circle) : ℂ) = (w : ℂ) ^ 2 from rfl,
      show w = Circle.exp (-θ / 4) from rfl, Circle.coe_exp, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * ((-θ / 4 : ℝ) * Complex.I) = ((-θ / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      ← Complex.exp_conj, Circle.coe_exp, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  have hu₂_sq : u₂ * u₂ = W₀ * s.1 := by
    rw [hu₂_eq, ← map_mul, ← map_mul, ← Circle.exp_add, add_halves, Circle.exp_arg]
    exact hz
  have hs_conj : u₂ * s.1 * u₂⁻¹ = W₀ := by
    have hW₀_sq : W₀ * W₀ = 1 := by
      apply Subtype.ext; ext i j
      have hcol (k : Fin 3) : ((W₀ * W₀ : specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single k 1 = Pi.single k 1 := by
        rw [Submonoid.coe_mul, ← mulVec_mulVec, toSO3_weylElement_inv_mulVec,
          toSO3_weylElement_inv_mulVec]
        ext a; fin_cases k <;> fin_cases a <;> simp
      have h0 := congrFun (hcol j) i
      simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply] using h0
    have hs_eq' : s.1 = W₀ * (W₀ * s.1) := by
      calc s.1 = (W₀ * W₀) * s.1 := by rw [hW₀_sq, one_mul]
        _ = W₀ * (W₀ * s.1) := mul_assoc _ _ _
    have hcomm : u₂ * W₀ = W₀ * u₂⁻¹ := by
      dsimp only [u₂, W₀]
      rw [← map_inv, ← map_inv torusHom, ← map_mul, ← map_mul, torusHom_mul_weylElement_inv_eq]
    calc u₂ * s.1 * u₂⁻¹
        = u₂ * (W₀ * (W₀ * s.1)) * u₂⁻¹ := by nth_rw 1 [hs_eq']
      _ = (u₂ * W₀) * (W₀ * s.1) * u₂⁻¹ := by rw [← mul_assoc u₂]
      _ = (W₀ * u₂⁻¹) * (u₂ * u₂) * u₂⁻¹ := by rw [hcomm, hu₂_sq]
      _ = W₀ := by group
  let H₂ := H₁.map (MulAut.conj u₂).toMonoidHom
  have hfin₂ : Finite H₂ := so3_finite_map_conj u₂
  have hcard₂ : Nat.card H₂ = 2 * m := by rw [so3_natCard_map_conj, hcard₁]
  have hC_le : so3CyclicSubgroup m ≤ H₂ := by
    intro R hR
    have hmem₁ : R ∈ S₁ := hS₁_eq ▸ hR
    rw [so3CyclicSubgroup_def] at hR
    obtain ⟨g, hg, rfl⟩ := hR
    obtain ⟨j, rfl⟩ := (mem_cyclicSubgroup_iff (2 * m)).mp hg
    refine ⟨toSO3 (torusHom (ZMod.toCircle j)), hmem₁.1, ?_⟩
    change u₂ * toSO3 (torusHom (ZMod.toCircle j)) * u₂⁻¹ = toSO3 (torusHom (ZMod.toCircle j))
    dsimp only [u₂]
    rw [← map_inv, ← map_mul, ← map_mul, show torusHom w * torusHom (ZMod.toCircle j) *
      (torusHom w)⁻¹ = torusHom (ZMod.toCircle j) from by
        rw [← map_mul, ← map_inv, ← map_mul, mul_comm w, mul_assoc, mul_inv_cancel, mul_one]]
  have hW₀_mem : W₀ ∈ H₂ := ⟨s.1, s.2, hs_conj⟩
  have hD_le : so3DihedralSubgroup m ≤ H₂ := by
    rw [so3DihedralSubgroup_def, Subgroup.map_le_iff_le_comap, binaryDihedralSubgroup_eq_closure m,
      Subgroup.closure_le]
    rintro g (rfl | rfl)
    · change toSO3 (binaryDihedralRotation m) ∈ H₂
      apply hC_le
      rw [so3CyclicSubgroup_def]
      refine ⟨binaryDihedralRotation m, ?_, rfl⟩
      rw [binaryDihedralRotation_def]
      exact (mem_cyclicSubgroup_iff (2 * m)).mpr ⟨(1 : ZMod (2 * m)), rfl⟩
    · exact hW₀_mem
  have hH₂_eq : H₂ = so3DihedralSubgroup m :=
    (Subgroup.eq_of_le_of_card_ge hD_le (by rw [hcard₂, natCard_so3DihedralSubgroup m])).symm
  refine ⟨u₂ * u₁, ?_⟩
  have hmap : H.map (MulAut.conj (u₂ * u₁)).toMonoidHom = H₂ := by
    ext x
    simp only [H₂, H₁, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨u₁ * a * u₁⁻¹, ⟨a, ha, rfl⟩, by group⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by group⟩
  rw [hmap, hH₂_eq]

end CaseDihedral

/-! ### 3. Case B: Tetrahedral Subgroup (`T`, `|H| = 12`) -/

section CaseTetrahedral

private noncomputable def tetUnit (i : Fin 4) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(1 / Real.sqrt 3) • WithLp.toLp 2 (tetVec i), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm : ‖WithLp.toLp 2 (tetVec i)‖ = Real.sqrt 3 := by
      have hsq : ‖WithLp.toLp 2 (tetVec i)‖ ^ 2 = 3 := by
        rw [← EuclideanSpace.dotProduct_ofLp_self]
        fin_cases i <;> simp [dotProduct, Fin.sum_univ_three] <;> norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm, one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]⟩

private lemma tetUnit_ofLp (i : Fin 4) (k : Fin 3) :
    (tetUnit i : EuclideanSpace ℝ (Fin 3)).ofLp k = tetVec i k / Real.sqrt 3 := by
  simp [tetUnit, div_eq_inv_mul]

private lemma inner_tetUnit (i j : Fin 4) :
    ⟪(tetUnit i : EuclideanSpace ℝ (Fin 3)), (tetUnit j : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      if i = j then 1 else -1 / 3 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp only [tetUnit_ofLp]
  have hid : ∀ a b : ℝ, a / Real.sqrt 3 * (b / Real.sqrt 3) = (a * b) / 3 := fun a b ↦ by
    rw [div_mul_div_comm, hsq]
  simp only [hid]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private def tetSphereStabilizer : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {R | ∀ i : Fin 4, R • tetUnit i ∈ Set.range tetUnit}
  one_mem' i := ⟨i, by simp⟩
  mul_mem' {R₁ R₂} h₁ h₂ i := by
    obtain ⟨j, hj⟩ := h₂ i; obtain ⟨k, hk⟩ := h₁ j
    exact ⟨k, by rw [mul_smul, ← hj, hk]⟩
  inv_mem' {R} h i := by
    let f : Fin 4 → Fin 4 := fun a ↦ (h a).choose
    have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦ by
      have h₁ := (h a₁).choose_spec; have h₂ := (h a₂).choose_spec
      change tetUnit (f a₁) = R • tetUnit a₁ at h₁
      change tetUnit (f a₂) = R • tetUnit a₂ at h₂
      rw [heq] at h₁
      by_contra hne
      have heq_u : tetUnit a₁ = tetUnit a₂ := by
        have := congrArg (R⁻¹ • ·) (h₁.symm.trans h₂)
        simpa [← mul_smul] using this
      have hin := inner_tetUnit a₁ a₂
      rw [heq_u, sphere_inner_self] at hin
      simp [hne] at hin; norm_num at hin
    obtain ⟨a, ha⟩ := (Finite.injective_iff_bijective.mp hf_inj).2 i
    refine ⟨a, ?_⟩
    have ha' := (h a).choose_spec
    change tetUnit (f a) = R • tetUnit a at ha'
    rw [ha] at ha'
    rw [ha', inv_smul_smul]

private lemma so3TetrahedralSubgroup_le_tetSphereStabilizer :
    so3TetrahedralSubgroup ≤ tetSphereStabilizer := fun R hR i ↦ by
  obtain ⟨j, hj⟩ := so3TetrahedralSubgroup_smul_tetVec ⟨R, hR⟩ i
  refine ⟨j, Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
  rw [coe_so3_smul_sphere]
  have hvec : (tetUnit i : EuclideanSpace ℝ (Fin 3)).ofLp = (1 / Real.sqrt 3) • tetVec i := by
    ext k; simp [tetUnit_ofLp, div_eq_inv_mul]
  have hvecj : (tetUnit j : EuclideanSpace ℝ (Fin 3)).ofLp = (1 / Real.sqrt 3) • tetVec j := by
    ext k; simp [tetUnit_ofLp, div_eq_inv_mul]
  rw [hvec, hvecj, Matrix.mulVec_smul, hj]

private lemma finite_and_card_tetSphereStabilizer :
    Finite tetSphereStabilizer ∧ Nat.card tetSphereStabilizer ≤ 12 := by
  let f_stab : tetSphereStabilizer → {p : Fin 4 × Fin 4 // p.1 ≠ p.2} := fun R ↦
    ⟨((R.2 0).choose, (R.2 1).choose), fun heq ↦ by
      have heq' : (R.2 0).choose = (R.2 1).choose := heq
      have h0 : tetUnit (R.2 0).choose = R.1 • tetUnit 0 := (R.2 0).choose_spec
      have h1 : tetUnit (R.2 1).choose = R.1 • tetUnit 1 := (R.2 1).choose_spec
      have h01 : R.1 • tetUnit 0 = R.1 • tetUnit 1 := by
        rw [← h0, ← h1, heq']
      have := inner_so3_smul_sphere R.1 (tetUnit 0) (tetUnit 1)
      rw [h01, sphere_inner_self, inner_tetUnit] at this
      simp at this; norm_num at this⟩
  have hinj_stab : Function.Injective f_stab := fun R₁ R₂ heq ↦ Subtype.ext
    (eq_of_smul_pair_eq (u₀ := tetUnit 0) (u₁ := tetUnit 1)
      (by rw [inner_tetUnit]; norm_num)
      (by have hfst : (R₁.2 0).choose = (R₂.2 0).choose := congrArg (fun p ↦ p.1.1) heq
          have a1 : tetUnit (R₁.2 0).choose = R₁.1 • tetUnit 0 := (R₁.2 0).choose_spec
          have a2 : tetUnit (R₂.2 0).choose = R₂.1 • tetUnit 0 := (R₂.2 0).choose_spec
          rw [hfst] at a1; exact a1.symm.trans a2)
      (by have hsnd : (R₁.2 1).choose = (R₂.2 1).choose := congrArg (fun p ↦ p.1.2) heq
          have a1 : tetUnit (R₁.2 1).choose = R₁.1 • tetUnit 1 := (R₁.2 1).choose_spec
          have a2 : tetUnit (R₂.2 1).choose = R₂.1 • tetUnit 1 := (R₂.2 1).choose_spec
          rw [hsnd] at a1; exact a1.symm.trans a2))
  have hfin_s : Finite tetSphereStabilizer := Finite.of_injective f_stab hinj_stab
  refine ⟨hfin_s, ?_⟩
  have hP_card : Nat.card {p : Fin 4 × Fin 4 // p.1 ≠ p.2} = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  exact hP_card ▸ Nat.card_le_card_of_injective f_stab hinj_stab

private lemma tet_point_of_dots {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx_in : ⟪(tetUnit 0 : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1 / 3)
    (hx_in1 : ⟪(tetUnit 1 : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      -1 / 3) :
    x = tetUnit 2 ∨ x = tetUnit 3 := by
  have hnorm3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt (a : ℝ) : Real.sqrt 3 * a / 3 = a * (1 / Real.sqrt 3) := by
    rw [one_div, ← div_eq_mul_inv, div_eq_div_iff (by norm_num) hnorm3.ne',
      mul_comm (Real.sqrt 3) a, mul_assoc, Real.mul_self_sqrt (by norm_num)]
  let y0 := Real.sqrt 3 * (x : EuclideanSpace ℝ (Fin 3)).ofLp 0
  let y1 := Real.sqrt 3 * (x : EuclideanSpace ℝ (Fin 3)).ofLp 1
  let y2 := Real.sqrt 3 * (x : EuclideanSpace ℝ (Fin 3)).ofLp 2
  have ht0 : tetVec 0 0 = 1 ∧ tetVec 0 1 = 1 ∧ tetVec 0 2 = 1 := ⟨by simp, by simp, by simp⟩
  have ht1 : tetVec 1 0 = 1 ∧ tetVec 1 1 = -1 ∧ tetVec 1 2 = -1 := ⟨by simp, by simp, by simp⟩
  have hd0 : (y0 + y1 + y2) / 3 = -1 / 3 := by
    have h1 := hx_in
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three] at h1
    simp only [tetUnit_ofLp, ht0.1, ht0.2.1, ht0.2.2] at h1
    calc (y0 + y1 + y2) / 3
        = (y0 / 3) + (y1 / 3) + (y2 / 3) := by ring
      _ = x.1.ofLp 0 * (1 / Real.sqrt 3) + x.1.ofLp 1 * (1 / Real.sqrt 3) +
            x.1.ofLp 2 * (1 / Real.sqrt 3) := by
          dsimp only [y0, y1, y2]; rw [hrt, hrt, hrt]
      _ = -1 / 3 := h1
  have hd1 : (y0 - y1 - y2) / 3 = -1 / 3 := by
    have h1 := hx_in1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three] at h1
    simp only [tetUnit_ofLp, ht1.1, ht1.2.1, ht1.2.2] at h1
    calc (y0 - y1 - y2) / 3
        = (y0 / 3) - (y1 / 3) - (y2 / 3) := by ring
      _ = x.1.ofLp 0 * (1 / Real.sqrt 3) + x.1.ofLp 1 * (-1 / Real.sqrt 3) +
            x.1.ofLp 2 * (-1 / Real.sqrt 3) := by
          dsimp only [y0, y1, y2]; rw [hrt, hrt, hrt]; ring
      _ = -1 / 3 := h1
  have hy0 : y0 = -1 := by linarith only [hd0, hd1]
  have hy2 : y2 = -y1 := by linarith only [hd0, hy0]
  have hnorm : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 3 := by
    have hn := EuclideanSpace.dotProduct_ofLp_self x.1
    rw [mem_sphere_zero_iff_norm.mp x.2, one_pow] at hn
    simp only [dotProduct, Fin.sum_univ_three, ← sq] at hn
    calc y0 ^ 2 + y1 ^ 2 + y2 ^ 2
        = Real.sqrt 3 ^ 2 * (x.1.ofLp 0 ^ 2 + x.1.ofLp 1 ^ 2 + x.1.ofLp 2 ^ 2) := by
          dsimp only [y0, y1, y2]; ring
      _ = 3 * 1 := by rw [hsq3, hn]
      _ = 3 := by norm_num
  have hy1_sq : y1 ^ 2 = 1 := by rw [hy0, hy2] at hnorm; linarith only [hnorm]
  have hmk (j : Fin 4) (s0 s1 s2 : ℝ) (hs0 : y0 = s0) (hs1 : y1 = s1) (hs2 : y2 = s2)
      (ht0' : tetVec j 0 = s0) (ht1' : tetVec j 1 = s1) (ht2' : tetVec j 2 = s2) :
      x = tetUnit j := by
    have h0 : x.1.ofLp 0 = tetVec j 0 / Real.sqrt 3 :=
      (eq_div_iff hnorm3.ne').mpr (by dsimp only [y0] at hs0; rw [mul_comm, hs0, ht0'])
    have h1 : x.1.ofLp 1 = tetVec j 1 / Real.sqrt 3 :=
      (eq_div_iff hnorm3.ne').mpr (by dsimp only [y1] at hs1; rw [mul_comm, hs1, ht1'])
    have h2 : x.1.ofLp 2 = tetVec j 2 / Real.sqrt 3 :=
      (eq_div_iff hnorm3.ne').mpr (by dsimp only [y2] at hs2; rw [mul_comm, hs2, ht2'])
    apply Subtype.ext; ext k; rw [tetUnit_ofLp]
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
  rcases sq_eq_one_iff.mp hy1_sq with hy1 | hy1
  · left; exact hmk 2 (-1) 1 (-1) hy0 hy1 (by rw [hy2, hy1]) (by simp) (by simp) (by simp)
  · right; exact hmk 3 (-1) (-1) 1 hy0 hy1 (by rw [hy2, hy1, neg_neg]) (by simp) (by simp) (by simp)

/-- **Tetrahedral branch of `SO(3)` classification**: if `H ≤ SO(3, ℝ)` has no fixed pole and
has an orbit of size `4` with stabilizer of size `3` (`|H| = 12`), then `H` is
`SO(3, ℝ)`-conjugate to `so3TetrahedralSubgroup`. -/
theorem so3_conj_tetrahedral_of_four_orbit
    (H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite H]
    (hfix : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p ≠ p)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hH12 : Nat.card H = 12)
    (hOrb : Nat.card (MulAction.orbit H v) = 4)
    (hStab : Nat.card (MulAction.stabilizer H v) = 3) :
    ∃ u : specialOrthogonalGroup (Fin 3) ℝ,
      H.map (MulAut.conj u).toMonoidHom = so3TetrahedralSubgroup := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (MulAction.orbit H v)
  let _ := Fintype.ofFinite (MulAction.stabilizer H v)
  have hno_neg : -v ∉ MulAction.orbit H v := by
    intro hmem
    have hex : ∃ h : MulAction.stabilizer H v, h ≠ 1 := by
      by_contra hall; push Not at hall
      have hcard1 : Fintype.card (MulAction.stabilizer H v) ≤ 1 := by
        rw [Fintype.card_le_one_iff_subsingleton]; exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      rw [← Nat.card_eq_fintype_card, hStab] at hcard1; omega
    obtain ⟨h, hh1⟩ := hex
    let v₀ : MulAction.orbit H v := ⟨v, MulAction.mem_orbit_self v⟩
    let nv₀ : MulAction.orbit H v := ⟨-v, hmem⟩
    have hrem_card :
        ((Finset.univ.erase v₀).erase nv₀ : Finset (MulAction.orbit H v)).card = 2 := by
      have hne : nv₀ ≠ v₀ := fun h0 ↦ sphere_ne_neg v (congrArg Subtype.val h0).symm
      rw [Finset.card_erase_of_mem (Finset.mem_erase_of_ne_of_mem hne (Finset.mem_univ _)),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hOrb]
    obtain ⟨w₁, w₂, hw12, hset⟩ := Finset.card_eq_two.mp hrem_card
    have hw_ne (w : MulAction.orbit H v)
        (hw : w ∈ ((Finset.univ.erase v₀).erase nv₀ : Finset (MulAction.orbit H v))) :
        w.1 ≠ v ∧ w.1 ≠ -v := by
      have h1 := Finset.ne_of_mem_erase hw
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      exact ⟨fun heq ↦ h2 (Subtype.ext heq), fun heq ↦ h1 (Subtype.ext heq)⟩
    have hperm (w : MulAction.orbit H v)
        (hw : w ∈ ((Finset.univ.erase v₀).erase nv₀ : Finset (MulAction.orbit H v))) :
        (⟨h.1.1 • w.1, by obtain ⟨g, hg⟩ := w.2; exact ⟨h.1 * g, by
          have hg' : g.1 • v = w.1 := hg
          change (h.1.1 * g.1) • v = h.1.1 • w.1; rw [mul_smul, hg']⟩⟩ : MulAction.orbit H v) ∈
            ((Finset.univ.erase v₀).erase nv₀ : Finset (MulAction.orbit H v)) := by
      have hne := hw_ne w hw
      refine Finset.mem_erase.mpr ⟨fun hnv ↦ hne.2 ?_, Finset.mem_erase.mpr ⟨fun hv ↦ hne.1 ?_,
        Finset.mem_univ _⟩⟩
      · have hsm : h.1.1 • w.1 = -v := congrArg Subtype.val hnv
        have := congrArg (h.1.1⁻¹ • ·) hsm
        rwa [inv_smul_smul, so3_smul_neg_sphere, so3_stabilizer_inv_smul h] at this
      · have hsm : h.1.1 • w.1 = v := congrArg Subtype.val hv
        have := congrArg (h.1.1⁻¹ • ·) hsm
        rwa [inv_smul_smul, so3_stabilizer_inv_smul h] at this
    have hw1_mem : w₁ ∈ ((Finset.univ.erase v₀).erase nv₀ : Finset (MulAction.orbit H v)) := by
      rw [hset]; simp
    have hw2_mem : w₂ ∈ ((Finset.univ.erase v₀).erase nv₀ : Finset (MulAction.orbit H v)) := by
      rw [hset]; simp
    have hw1_ne := hw_ne w₁ hw1_mem
    have hact1 := hperm w₁ hw1_mem
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hact1
    rcases hact1 with hfix1 | hswap1
    · exact so3_stabilizer_ne_one_not_fixes_of_ne_pm hw1_ne.1 hw1_ne.2 hh1
        (congrArg Subtype.val hfix1)
    · have hact2 := hperm w₂ hw2_mem
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hact2
      rcases hact2 with hswap2 | hfix2
      · have hsq_fix : (h ^ 2).1.1 • w₁.1 = w₁.1 := by
          rw [sq, Subgroup.coe_mul, Submonoid.coe_mul, mul_smul]
          have h1' : h.1.1 • w₁.1 = w₂.1 := congrArg Subtype.val hswap1
          have h2' : h.1.1 • w₂.1 = w₁.1 := congrArg Subtype.val hswap2
          rw [h1', h2']
        have hsq_ne1 : h ^ 2 ≠ 1 := fun h0 ↦ by
          have hord : orderOf h ∣ 2 := orderOf_dvd_of_pow_eq_one h0
          have hord3 : orderOf h ∣ 3 := by
            have hc := orderOf_dvd_natCard h; rwa [hStab] at hc
          have h1' : orderOf h = 1 := Nat.dvd_one.mp (Nat.dvd_gcd hord hord3)
          exact hh1 (orderOf_eq_one_iff.mp h1')
        exact so3_stabilizer_ne_one_not_fixes_of_ne_pm hw1_ne.1 hw1_ne.2 hsq_ne1 hsq_fix
      · have hw2_ne := hw_ne w₂ hw2_mem
        exact so3_stabilizer_ne_one_not_fixes_of_ne_pm hw2_ne.1 hw2_ne.2 hh1
          (congrArg Subtype.val hfix2)
  have horb_other : ∀ w₁ w₂ : MulAction.orbit H v, w₁.1 ≠ v → w₂.1 ≠ v →
      ∃ h : MulAction.stabilizer H v, h.1.1 • w₁.1 = w₂.1 := by
    have hc_eq : Nat.card {x : MulAction.orbit H v // x.1 ≠ v} =
        Nat.card (MulAction.stabilizer H v) := by
      have hc := card_orbit_ne (H := H) v
      rw [hOrb] at hc
      rw [hStab]; omega
    intro w₁ w₂ hw₁ hw₂
    exact stab_orbit_surj_of_card_eq (P := fun x ↦ x ≠ v)
      (fun h _ hx ↦ so3_stabilizer_smul_ne h hx)
      w₁ hw₁ (fun h hh1 ↦ so3_stabilizer_ne_one_not_fixes_of_ne_pm hw₁
        (fun hn ↦ hno_neg (hn ▸ w₁.2)) hh1) hc_eq w₂ hw₂
  let v₀ : MulAction.orbit H v := ⟨v, MulAction.mem_orbit_self v⟩
  have hne_exists : ∃ w : MulAction.orbit H v, w.1 ≠ v := by
    by_contra hall; push Not at hall
    have hcard1 : Fintype.card (MulAction.orbit H v) ≤ 1 := by
      rw [Fintype.card_le_one_iff_subsingleton]
      exact ⟨fun a b ↦ Subtype.ext ((hall a).trans (hall b).symm)⟩
    rw [← Nat.card_eq_fintype_card, hOrb] at hcard1; omega
  obtain ⟨v₁, hv₁⟩ := hne_exists
  have hinner_const : ∀ w : MulAction.orbit H v, w.1 ≠ v →
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (w.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    intro w hw
    obtain ⟨h, hh⟩ := horb_other v₁ w hv₁ hw
    have hv' : v = h.1.1 • v := h.2.symm
    nth_rw 1 [hv']
    rw [← hh, inner_so3_smul_sphere]
  have hinner_val :
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1 / 3 := by
    have hsum := so3_inner_orbit_sum_zero hfix v
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)] at hsum
    have herase : Finset.sum (Finset.univ.erase v₀)
        (fun x : MulAction.orbit H v ↦
          ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) =
        3 * ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
      rw [Finset.sum_congr rfl fun x hx ↦ hinner_const x (fun heq ↦
          Finset.ne_of_mem_erase hx (Subtype.ext heq)), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hOrb, nsmul_eq_mul]
      norm_num
    have hv0 : ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 :=
      sphere_inner_self v
    rw [herase, hv0] at hsum
    linarith only [hsum]
  have hdot : ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(tetUnit 0 : EuclideanSpace ℝ (Fin 3)), (tetUnit 1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    rw [hinner_val, inner_tetUnit]; norm_num
  have hlt : ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 2 < 1 := by
    rw [hinner_val]; norm_num
  obtain ⟨g, hg0, hg1⟩ := exists_so3_map_pair hdot hlt
  let H' := H.map (MulAut.conj g).toMonoidHom
  have hfin' : Finite H' := so3_finite_map_conj g
  have hcard' : Nat.card H' = 12 := by rw [so3_natCard_map_conj, hH12]
  have horb_sub : ∀ x ∈ MulAction.orbit H' (tetUnit 0), x ∈ Set.range tetUnit := by
    intro x hx
    by_cases hx0 : x = tetUnit 0
    · exact ⟨0, hx0.symm⟩
    by_cases hx1 : x = tetUnit 1
    · exact ⟨1, hx1.symm⟩
    have hx_in : ⟪(tetUnit 0 : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        -1 / 3 := by
      rw [← hg0] at hx
      obtain ⟨⟨w, hw⟩, hgw⟩ := (so3_conj_smul_mem_orbit g v (g⁻¹ • x)).mp (by
        rwa [smul_inv_smul])
      have hw_eq : w • v = g⁻¹ • x := hgw
      have hgw' : g • (w • v) = x := by
        have := congrArg (g • ·) hw_eq; rwa [smul_inv_smul] at this
      have hwne : w • v ≠ v := fun hweq ↦ hx0 (by rw [← hgw', hweq, hg0])
      rw [← hg0, ← hgw', inner_so3_smul_sphere,
        hinner_const ⟨w • v, ⟨w, hw⟩, rfl⟩ hwne, hinner_val]
    have hx_in1 : ⟪(tetUnit 1 : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
        -1 / 3 := by
      obtain ⟨k, hk⟩ := v₁.2
      let k' : H' := ⟨MulAut.conj g k, ⟨k.1, k.2, rfl⟩⟩
      have hk0 : k'.1 • tetUnit 0 = tetUnit 1 := by
        change (g * k.1 * g⁻¹) • tetUnit 0 = tetUnit 1
        rw [← hg0, mul_smul, mul_smul, inv_smul_smul, show k.1 • v = v₁.1 from hk, hg1]
      have hkx : k'⁻¹.1 • x ∈ MulAction.orbit H' (tetUnit 0) := by
        obtain ⟨h', hh'⟩ := hx
        have hh'' : h'.1 • tetUnit 0 = x := hh'
        exact ⟨k'⁻¹ * h', by change (k'.1⁻¹ * h'.1) • tetUnit 0 = k'.1⁻¹ • x
                             rw [mul_smul, hh'']⟩
      have hkx0 : k'⁻¹.1 • x ≠ tetUnit 0 := fun h0 ↦ hx1 (by
        have := congrArg (k'.1 • ·) h0; simpa [hk0] using this)
      have hin0 : ⟪(tetUnit 1 : EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
          ⟪(tetUnit 0 : EuclideanSpace ℝ (Fin 3)),
            ((k'⁻¹.1 • x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
        rw [← hk0]; exact inner_so3_smul_left k'.1 (tetUnit 0) x
      rw [hin0]
      rw [← hg0] at hkx
      obtain ⟨⟨w, hw⟩, hgw⟩ := (so3_conj_smul_mem_orbit g v (g⁻¹ • (k'⁻¹.1 • x))).mp (by
        rwa [smul_inv_smul])
      have hw_eq : w • v = g⁻¹ • (k'⁻¹.1 • x) := hgw
      have hgw' : g • (w • v) = k'⁻¹.1 • x := by
        have := congrArg (g • ·) hw_eq; rwa [smul_inv_smul] at this
      have hwne : w • v ≠ v := fun hweq ↦ hkx0 (by rw [← hgw', hweq, hg0])
      rw [← hg0, ← hgw', inner_so3_smul_sphere,
        hinner_const ⟨w • v, ⟨w, hw⟩, rfl⟩ hwne, hinner_val]
    rcases tet_point_of_dots hx_in hx_in1 with h2 | h3
    · exact ⟨2, h2.symm⟩
    · exact ⟨3, h3.symm⟩
  have htet_sub : ∀ i : Fin 4, tetUnit i ∈ MulAction.orbit H' (tetUnit 0) :=
    range_eq_orbit_of_card_eq horb_sub (by
      dsimp only [H']; rw [← hg0, natCard_orbit_map_conj, hOrb, Fintype.card_fin])
  have hH'_le : H' ≤ tetSphereStabilizer := fun R hR i ↦ by
    obtain ⟨⟨h₁, hh₁⟩, hh_eq⟩ := htet_sub i
    exact horb_sub _ ⟨⟨R * h₁, mul_mem hR hh₁⟩, by
      have hh' : h₁ • tetUnit 0 = tetUnit i := hh_eq
      change (R * h₁) • tetUnit 0 = R • tetUnit i; rw [mul_smul, hh']⟩
  obtain ⟨hfin_s, hstab_card⟩ := finite_and_card_tetSphereStabilizer
  have hT_eq : so3TetrahedralSubgroup = tetSphereStabilizer :=
    Subgroup.eq_of_le_of_card_ge so3TetrahedralSubgroup_le_tetSphereStabilizer
      (by rw [natCard_so3TetrahedralSubgroup]; exact hstab_card)
  have hH'_eq : H' = tetSphereStabilizer :=
    Subgroup.eq_of_le_of_card_ge hH'_le (by rw [hcard']; exact hstab_card)
  exact ⟨g, hH'_eq.trans hT_eq.symm⟩

end CaseTetrahedral

/-! ### 4. Case C: Octahedral Subgroup (`O`, `|H| = 24`) -/

section CaseOctahedral

/-- Standard signed coordinate axis unit vectors `±e₀, ±e₁, ±e₂` on `S²`. -/
noncomputable def octUnit (p : Fin 3 × Bool) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨if p.2 then EuclideanSpace.single p.1 1 else -EuclideanSpace.single p.1 1, by
    rw [mem_sphere_zero_iff_norm]; split_ifs <;> simp⟩

@[simp] theorem coe_octUnit (p : Fin 3 × Bool) :
    (octUnit p : EuclideanSpace ℝ (Fin 3)) =
      if p.2 then EuclideanSpace.single p.1 1 else -EuclideanSpace.single p.1 1 :=
  (rfl)

theorem inner_octUnit (p q : Fin 3 × Bool) :
    ⟪(octUnit p : EuclideanSpace ℝ (Fin 3)), (octUnit q : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      if p.1 = q.1 then (if p.2 = q.2 then 1 else -1) else 0 := by
  rcases p with ⟨i, b₁⟩; rcases q with ⟨j, b₂⟩
  fin_cases i <;> cases b₁ <;> fin_cases j <;> cases b₂ <;>
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

theorem octUnit_ne_of_ne {p q : Fin 3 × Bool} (hpq : p ≠ q) : octUnit p ≠ octUnit q := by
  intro heq
  have hin := inner_octUnit p q
  rw [heq, sphere_inner_self] at hin
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
    simp [h1, h2] at hin; norm_num at hin
  · simp [h1] at hin

private def octSphereStabilizer : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {R | ∀ p : Fin 3 × Bool, R • octUnit p ∈ Set.range octUnit}
  one_mem' p := ⟨p, by simp⟩
  mul_mem' {R₁ R₂} h₁ h₂ p := by
    obtain ⟨q, hq⟩ := h₂ p; obtain ⟨r, hr⟩ := h₁ q
    exact ⟨r, by rw [mul_smul, ← hq, hr]⟩
  inv_mem' {R} h p := by
    let f : Fin 3 × Bool → Fin 3 × Bool := fun a ↦ (h a).choose
    have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦ by
      have h₁ := (h a₁).choose_spec; have h₂ := (h a₂).choose_spec
      change octUnit (f a₁) = R • octUnit a₁ at h₁
      change octUnit (f a₂) = R • octUnit a₂ at h₂
      rw [heq] at h₁
      by_contra hne
      have heq_u : octUnit a₁ = octUnit a₂ := by
        have := congrArg (R⁻¹ • ·) (h₁.symm.trans h₂)
        simpa [← mul_smul] using this
      exact octUnit_ne_of_ne hne heq_u
    obtain ⟨a, ha⟩ := (Finite.injective_iff_bijective.mp hf_inj).2 p
    refine ⟨a, ?_⟩
    have ha' := (h a).choose_spec
    change octUnit (f a) = R • octUnit a at ha'
    rw [ha] at ha'
    rw [ha', inv_smul_smul]

private lemma so3OctahedralSubgroup_le_octSphereStabilizer :
    so3OctahedralSubgroup ≤ octSphereStabilizer := fun R hR p ↦ by
  obtain ⟨k, hk⟩ := so3OctahedralSubgroup_smul_axis ⟨R, hR⟩ p.1
  rcases p with ⟨j, b⟩
  rcases hk with hk | hk
  · refine ⟨(k, b), Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
    rw [coe_so3_smul_sphere]
    cases b
    · change (-(Pi.single k 1 : Fin 3 → ℝ)) = (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (-Pi.single j 1)
      rw [Matrix.mulVec_neg, hk]
    · change (Pi.single k 1 : Fin 3 → ℝ) = (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1
      rw [hk]
  · refine ⟨(k, !b), Subtype.ext (WithLp.ofLp_injective 2 ?_)⟩
    rw [coe_so3_smul_sphere]
    cases b
    · change (Pi.single k 1 : Fin 3 → ℝ) = (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (-Pi.single j 1)
      rw [Matrix.mulVec_neg, hk, neg_neg]
    · change (-(Pi.single k 1 : Fin 3 → ℝ)) = (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1
      rw [hk]

private lemma finite_and_card_octSphereStabilizer :
    Finite octSphereStabilizer ∧ Nat.card octSphereStabilizer ≤ 24 := by
  let f_stab : octSphereStabilizer → {p : (Fin 3 × Bool) × (Fin 3 × Bool) // p.1.1 ≠ p.2.1} :=
    fun R ↦ ⟨((R.2 (0, true)).choose, (R.2 (1, true)).choose), fun heq ↦ by
      have heq' : ((R.2 (0, true)).choose).1 = ((R.2 (1, true)).choose).1 := heq
      have h0 : octUnit (R.2 (0, true)).choose = R.1 • octUnit (0, true) :=
        (R.2 (0, true)).choose_spec
      have h1 : octUnit (R.2 (1, true)).choose = R.1 • octUnit (1, true) :=
        (R.2 (1, true)).choose_spec
      have := inner_so3_smul_sphere R.1 (octUnit (0, true)) (octUnit (1, true))
      rw [← h0, ← h1, inner_octUnit, inner_octUnit, heq'] at this
      simp at this; split_ifs at this <;> norm_num at this⟩
  have hinj_stab : Function.Injective f_stab := fun R₁ R₂ heq ↦ Subtype.ext
    (eq_of_smul_pair_eq (u₀ := octUnit (0, true)) (u₁ := octUnit (1, true))
      (by rw [inner_octUnit]; simp)
      (by have hfst : (R₁.2 (0, true)).choose = (R₂.2 (0, true)).choose :=
            congrArg (fun p ↦ p.1.1) heq
          have a1 : octUnit (R₁.2 (0, true)).choose = R₁.1 • octUnit (0, true) :=
            (R₁.2 (0, true)).choose_spec
          have a2 : octUnit (R₂.2 (0, true)).choose = R₂.1 • octUnit (0, true) :=
            (R₂.2 (0, true)).choose_spec
          rw [hfst] at a1; exact a1.symm.trans a2)
      (by have hsnd : (R₁.2 (1, true)).choose = (R₂.2 (1, true)).choose :=
            congrArg (fun p ↦ p.1.2) heq
          have a1 : octUnit (R₁.2 (1, true)).choose = R₁.1 • octUnit (1, true) :=
            (R₁.2 (1, true)).choose_spec
          have a2 : octUnit (R₂.2 (1, true)).choose = R₂.1 • octUnit (1, true) :=
            (R₂.2 (1, true)).choose_spec
          rw [hsnd] at a1; exact a1.symm.trans a2))
  have hfin_s : Finite octSphereStabilizer := Finite.of_injective f_stab hinj_stab
  refine ⟨hfin_s, ?_⟩
  have hP_card : Nat.card {p : (Fin 3 × Bool) × (Fin 3 × Bool) // p.1.1 ≠ p.2.1} = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  exact hP_card ▸ Nat.card_le_card_of_injective f_stab hinj_stab

private lemma oct_point_of_orth {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx_orth0 : ⟪(octUnit (0, true) : EuclideanSpace ℝ (Fin 3)),
      (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (hx_orth1 : ⟪(octUnit (1, true) : EuclideanSpace ℝ (Fin 3)),
      (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0) :
    x = octUnit (2, true) ∨ x = octUnit (2, false) := by
  have hx0' : (x : EuclideanSpace ℝ (Fin 3)).ofLp 0 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] using hx_orth0
  have hx1' : (x : EuclideanSpace ℝ (Fin 3)).ofLp 1 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] using hx_orth1
  have hnorm : (x : EuclideanSpace ℝ (Fin 3)).ofLp 2 ^ 2 = 1 := by
    have hn := EuclideanSpace.dotProduct_ofLp_self x.1
    rw [mem_sphere_zero_iff_norm.mp x.2, one_pow] at hn
    simpa [dotProduct, Fin.sum_univ_three, hx0', hx1', sq] using hn
  rcases sq_eq_one_iff.mp hnorm with h2 | h2
  · left; exact Subtype.ext (by ext m; fin_cases m <;> simp [hx0', hx1', h2])
  · right; exact Subtype.ext (by ext m; fin_cases m <;> simp [hx0', hx1', h2])

/-- **Octahedral branch of `SO(3)` classification**: if `H ≤ SO(3, ℝ)` has no fixed pole and
has an orbit of size `6` with stabilizer of size `4` (`|H| = 24`), then `H` is
`SO(3, ℝ)`-conjugate to `so3OctahedralSubgroup`. -/
theorem so3_conj_octahedral_of_six_orbit
    (H : Subgroup (specialOrthogonalGroup (Fin 3) ℝ)) [Finite H]
    (hfix : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∃ h ∈ H, (h : specialOrthogonalGroup (Fin 3) ℝ) • p ≠ p)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hH24 : Nat.card H = 24)
    (hOrb : Nat.card (MulAction.orbit H v) = 6)
    (hStab : Nat.card (MulAction.stabilizer H v) = 4) :
    ∃ u : specialOrthogonalGroup (Fin 3) ℝ,
      H.map (MulAut.conj u).toMonoidHom = so3OctahedralSubgroup := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (MulAction.orbit H v)
  let _ := Fintype.ofFinite (MulAction.stabilizer H v)
  have hneg_mem : -v ∈ MulAction.orbit H v :=
    neg_mem_orbit_of_not_dvd hOrb hStab (by decide)
  have horb_other : ∀ w₁ w₂ : MulAction.orbit H v, (w₁.1 ≠ v ∧ w₁.1 ≠ -v) →
      (w₂.1 ≠ v ∧ w₂.1 ≠ -v) → ∃ h : MulAction.stabilizer H v, h.1.1 • w₁.1 = w₂.1 := by
    have hc_eq : Nat.card {x : MulAction.orbit H v // x.1 ≠ v ∧ x.1 ≠ -v} =
        Nat.card (MulAction.stabilizer H v) := by
      have hc := card_orbit_ne_pm hneg_mem
      rw [hOrb] at hc
      rw [hStab]; omega
    intro w₁ w₂ hw₁ hw₂
    exact stab_orbit_surj_of_card_eq (P := fun x ↦ x ≠ v ∧ x ≠ -v)
      (fun h _ ⟨hx1, hx2⟩ ↦ ⟨so3_stabilizer_smul_ne h hx1, so3_stabilizer_smul_ne_neg h hx2⟩)
      w₁ hw₁ (fun h hh1 ↦ so3_stabilizer_ne_one_not_fixes_of_ne_pm hw₁.1 hw₁.2 hh1)
      hc_eq w₂ hw₂
  let v₀ : MulAction.orbit H v := ⟨v, MulAction.mem_orbit_self v⟩
  let nv₀ : MulAction.orbit H v := ⟨-v, hneg_mem⟩
  have hne_exists : ∃ w : MulAction.orbit H v, w.1 ≠ v ∧ w.1 ≠ -v := by
    have hcard : ((Finset.univ.erase v₀).erase nv₀ : Finset (MulAction.orbit H v)).card = 4 := by
      have hne : nv₀ ≠ v₀ := fun h0 ↦ sphere_ne_neg v (congrArg Subtype.val h0).symm
      rw [Finset.card_erase_of_mem (Finset.mem_erase_of_ne_of_mem hne (Finset.mem_univ _)),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hOrb]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase v₀).erase nv₀ :
      Finset (MulAction.orbit H v)).card)
    exact ⟨w, fun h1 ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw) (Subtype.ext h1),
      fun h2 ↦ Finset.ne_of_mem_erase hw (Subtype.ext h2)⟩
  obtain ⟨v₁, hv₁⟩ := hne_exists
  have hinner_const : ∀ w : MulAction.orbit H v, (w.1 ≠ v ∧ w.1 ≠ -v) →
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (w.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    intro w hw
    obtain ⟨h, hh⟩ := horb_other v₁ w hv₁ hw
    have hv' : v = h.1.1 • v := h.2.symm
    nth_rw 1 [hv']
    rw [← hh, inner_so3_smul_sphere]
  have hinner_val : ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
    have hsum := so3_inner_orbit_sum_zero hfix v
    have hne : nv₀ ≠ v₀ := fun h0 ↦ sphere_ne_neg v (congrArg Subtype.val h0).symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀),
      ← Finset.add_sum_erase (Finset.univ.erase v₀) _
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)] at hsum
    have herase : Finset.sum ((Finset.univ.erase v₀).erase nv₀)
        (fun x : MulAction.orbit H v ↦
          ⟪(v : EuclideanSpace ℝ (Fin 3)), (x.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ) =
        4 * ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
      rw [Finset.sum_congr rfl fun x hx ↦ hinner_const x
          ⟨fun h1 ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx) (Subtype.ext h1),
           fun h2 ↦ Finset.ne_of_mem_erase hx (Subtype.ext h2)⟩,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase_of_ne_of_mem hne
          (Finset.mem_univ _)),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hOrb, nsmul_eq_mul]
      norm_num
    have hv0 : ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 1 :=
      sphere_inner_self v
    have hnv0 : ⟪(v : EuclideanSpace ℝ (Fin 3)), (nv₀.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = -1 :=
      sphere_inner_neg_self v
    rw [herase, hv0, hnv0] at hsum
    linarith only [hsum]
  have hdot : ⟪(v : EuclideanSpace ℝ (Fin 3)), (v₁.1 : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
      ⟪(octUnit (0, true) : EuclideanSpace ℝ (Fin 3)),
        (octUnit (1, true) : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
    rw [hinner_val, inner_octUnit]; simp
  obtain ⟨g, hg0, hg1⟩ := exists_so3_map_pair hdot (by rw [hinner_val]; norm_num)
  let H' := H.map (MulAut.conj g).toMonoidHom
  have hfin' : Finite H' := so3_finite_map_conj g
  have hcard' : Nat.card H' = 24 := by rw [so3_natCard_map_conj, hH24]
  have horb_sub : ∀ x ∈ MulAction.orbit H' (octUnit (0, true)), x ∈ Set.range octUnit := by
    intro x hx
    by_cases hx0 : x = octUnit (0, true)
    · exact ⟨(0, true), hx0.symm⟩
    by_cases hnx0 : x = octUnit (0, false)
    · exact ⟨(0, false), hnx0.symm⟩
    have hx_orth0 : ⟪(octUnit (0, true) : EuclideanSpace ℝ (Fin 3)),
        (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
      rw [← hg0] at hx
      obtain ⟨⟨w, hw⟩, hw_eq⟩ := (so3_conj_smul_mem_orbit g v (g⁻¹ • x)).mp (by
        rwa [smul_inv_smul])
      have hw_eq' : w • v = g⁻¹ • x := hw_eq
      have hgw : g • (w • v) = x := by
        have := congrArg (g • ·) hw_eq'; rwa [smul_inv_smul] at this
      have hw1 : w • v ≠ v := fun heq ↦ hx0 (by rw [← hgw, heq, hg0])
      have hw2 : w • v ≠ -v := fun heq ↦ hnx0 (by
        have h' : g • (-v) = octUnit (0, false) := by
          rw [so3_smul_neg_sphere, hg0]
          exact Subtype.ext (by ext k; fin_cases k <;> simp)
        rw [← hgw, heq, h'])
      rw [← hg0, ← hgw, inner_so3_smul_sphere,
        hinner_const ⟨w • v, ⟨w, hw⟩, rfl⟩ ⟨hw1, hw2⟩, hinner_val]
    by_cases hx1 : x = octUnit (1, true)
    · exact ⟨(1, true), hx1.symm⟩
    by_cases hnx1 : x = octUnit (1, false)
    · exact ⟨(1, false), hnx1.symm⟩
    have hx_orth1 : ⟪(octUnit (1, true) : EuclideanSpace ℝ (Fin 3)),
        (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
      obtain ⟨k, hk⟩ := v₁.2
      let k' : H' := ⟨MulAut.conj g k, ⟨k.1, k.2, rfl⟩⟩
      have hk0 : k'.1 • octUnit (0, true) = octUnit (1, true) := by
        change (g * k.1 * g⁻¹) • octUnit (0, true) = octUnit (1, true)
        rw [← hg0, mul_smul, mul_smul, inv_smul_smul, show k.1 • v = v₁.1 from hk, hg1]
      have hkx : k'⁻¹.1 • x ∈ MulAction.orbit H' (octUnit (0, true)) := by
        obtain ⟨h', hh'⟩ := hx
        have hh'' : h'.1 • octUnit (0, true) = x := hh'
        exact ⟨k'⁻¹ * h', by change (k'.1⁻¹ * h'.1) • octUnit (0, true) = k'.1⁻¹ • x
                             rw [mul_smul, hh'']⟩
      have hkx0 : k'⁻¹.1 • x ≠ octUnit (0, true) := fun h0 ↦ hx1 (by
        have := congrArg (k'.1 • ·) h0; simpa [hk0] using this)
      have hknx0 : k'⁻¹.1 • x ≠ octUnit (0, false) := fun h0 ↦ hnx1 (by
        have h' : k'.1 • octUnit (0, false) = octUnit (1, false) := by
          have : octUnit (0, false) = -octUnit (0, true) :=
            Subtype.ext (by ext m; fin_cases m <;> simp)
          have : octUnit (1, false) = -octUnit (1, true) :=
            Subtype.ext (by ext m; fin_cases m <;> simp)
          rw [‹octUnit (0, false) = _›, ‹octUnit (1, false) = _›, so3_smul_neg_sphere, hk0]
        have := congrArg (k'.1 • ·) h0; simpa [h'] using this)
      have hin0 : ⟪(octUnit (1, true) : EuclideanSpace ℝ (Fin 3)),
          (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ =
          ⟪(octUnit (0, true) : EuclideanSpace ℝ (Fin 3)),
            ((k'⁻¹.1 • x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
              EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
        rw [← hk0]; exact inner_so3_smul_left k'.1 (octUnit (0, true)) x
      rw [hin0]
      rw [← hg0] at hkx
      obtain ⟨⟨w, hw⟩, hw_eq⟩ := (so3_conj_smul_mem_orbit g v (g⁻¹ • (k'⁻¹.1 • x))).mp (by
        rwa [smul_inv_smul])
      have hw_eq' : w • v = g⁻¹ • (k'⁻¹.1 • x) := hw_eq
      have hgw : g • (w • v) = k'⁻¹.1 • x := by
        have := congrArg (g • ·) hw_eq'; rwa [smul_inv_smul] at this
      have hw1 : w • v ≠ v := fun heq ↦ hkx0 (by rw [← hgw, heq, hg0])
      have hw2 : w • v ≠ -v := fun heq ↦ hknx0 (by
        have h' : g • (-v) = octUnit (0, false) := by
          rw [so3_smul_neg_sphere, hg0]
          exact Subtype.ext (by ext m; fin_cases m <;> simp)
        rw [← hgw, heq, h'])
      rw [← hg0, ← hgw, inner_so3_smul_sphere,
        hinner_const ⟨w • v, ⟨w, hw⟩, rfl⟩ ⟨hw1, hw2⟩, hinner_val]
    rcases oct_point_of_orth hx_orth0 hx_orth1 with h2 | h2
    · exact ⟨(2, true), h2.symm⟩
    · exact ⟨(2, false), h2.symm⟩
  have hoct_sub : ∀ p : Fin 3 × Bool, octUnit p ∈ MulAction.orbit H' (octUnit (0, true)) :=
    range_eq_orbit_of_card_eq horb_sub (by
      dsimp only [H']
      rw [← hg0, natCard_orbit_map_conj, hOrb, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool])
  have hH'_le : H' ≤ octSphereStabilizer := fun R hR p ↦ by
    obtain ⟨⟨h₁, hh₁⟩, hh_eq⟩ := hoct_sub p
    exact horb_sub _ ⟨⟨R * h₁, mul_mem hR hh₁⟩, by
      have hh' : h₁ • octUnit (0, true) = octUnit p := hh_eq
      change (R * h₁) • octUnit (0, true) = R • octUnit p; rw [mul_smul, hh']⟩
  obtain ⟨hfin_s, hstab_card⟩ := finite_and_card_octSphereStabilizer
  have hO_eq : so3OctahedralSubgroup = octSphereStabilizer :=
    Subgroup.eq_of_le_of_card_ge so3OctahedralSubgroup_le_octSphereStabilizer
      (by rw [natCard_so3OctahedralSubgroup]; exact hstab_card)
  have hH'_eq : H' = octSphereStabilizer :=
    Subgroup.eq_of_le_of_card_ge hH'_le (by rw [hcard']; exact hstab_card)
  exact ⟨g, hH'_eq.trans hO_eq.symm⟩

end CaseOctahedral

end TauCeti.SU2

end
