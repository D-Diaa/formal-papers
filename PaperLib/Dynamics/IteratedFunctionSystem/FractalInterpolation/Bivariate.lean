module

public import PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic

/-!
# Bivariate Spatial Fractal Interpolation Maps and Graph Attractors

Specializes `PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic` to planar domains
$D \subseteq \mathbb{R} \times \mathbb{R}$, defining the spatial iterated function system map
`Dynamics.spatialRBMap` on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$, planar examples on
$[0, 2] \times [0, 1]$ illustrating compatibility and vertical contractivity, and spatial graph
self-affinity and weighted attractor identifications.

## Main declarations

- `Dynamics.spatialRBMap`, `Dynamics.spatialRBMap_prodAssoc`,
  `Dynamics.isRBCompatible_rbTwoPiecePlanar`, `Dynamics.fif_rbTwoPiecePlanar_eq_fst`,
  `Dynamics.isRBCompatible_rbTwoPiecePlanarExpanding`,
  `Dynamics.not_isRBCompatible_rbTwoPiecePlanarShifted`,
  `Dynamics.IsRBCompatible.spatialFIFGraph`, `Dynamics.IsRBCompatible.spatialGraphCompacts`,
  `Dynamics.IsRBCompatible.iUnion_spatialRBMap_spatialFIFGraph_eq`,
  `Dynamics.IsRBCompatible.spatialGraphCompacts_eq_attractor`,
  `Dynamics.IsRBCompatible.prodAssoc_toProd_image_attractor_eq_spatialFIFGraph`.
-/

public section

namespace Dynamics

section BivariateSpatialMapsAndWitnesses

open Set

/-- Spatial iterated function system map
$w_n(x, y, z) := \bigl((L_n(x, y))_1, (L_n(x, y))_2, \alpha_n z + Q_n(x, y)\bigr)$ on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
@[expose]
def spatialRBMap {ι : Type*} (L : ι → ℝ × ℝ → ℝ × ℝ) (α : ι → ℝ) (Q : ι → ℝ × ℝ → ℝ) (n : ι)
    (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((L n (v.1, v.2.1)).1, (L n (v.1, v.2.1)).2, α n * v.2.2 + Q n (v.1, v.2.1))

/-- Definitional unfolding of `Dynamics.spatialRBMap`. -/
lemma spatialRBMap_def {ι : Type*} (L : ι → ℝ × ℝ → ℝ × ℝ) (α : ι → ℝ) (Q : ι → ℝ × ℝ → ℝ)
    (n : ι) :
    spatialRBMap L α Q n =
      fun v ↦ ((L n (v.1, v.2.1)).1, (L n (v.1, v.2.1)).2, α n * v.2.2 + Q n (v.1, v.2.1)) := rfl

/-- Pointwise evaluation of `Dynamics.spatialRBMap`. -/
@[simp, grind =] lemma spatialRBMap_apply {ι : Type*} (L : ι → ℝ × ℝ → ℝ × ℝ) (α : ι → ℝ)
    (Q : ι → ℝ × ℝ → ℝ) (n : ι) (v : ℝ × ℝ × ℝ) :
    spatialRBMap L α Q n v =
      ((L n (v.1, v.2.1)).1, (L n (v.1, v.2.1)).2, α n * v.2.2 + Q n (v.1, v.2.1)) := rfl

/-- Conjugacy between `Dynamics.spatialRBMap` and `Dynamics.rbSkewMap` via
`Homeomorph.prodAssoc ℝ ℝ ℝ`. -/
@[grind =] theorem spatialRBMap_prodAssoc {ι : Type*} (L : ι → ℝ × ℝ → ℝ × ℝ) (α : ι → ℝ)
    (Q : ι → ℝ × ℝ → ℝ) (n : ι) (p : (ℝ × ℝ) × ℝ) :
    spatialRBMap L α Q n (Homeomorph.prodAssoc ℝ ℝ ℝ p) =
      Homeomorph.prodAssoc ℝ ℝ ℝ (rbSkewMap (L n) (α n) (Q n) p) := rfl

/-- Inverse-direction conjugacy between `Dynamics.spatialRBMap` and `Dynamics.rbSkewMap` along
`(Homeomorph.prodAssoc ℝ ℝ ℝ).symm`. -/
@[grind =] theorem prodAssoc_symm_spatialRBMap {ι : Type*} (L : ι → ℝ × ℝ → ℝ × ℝ) (α : ι → ℝ)
    (Q : ι → ℝ × ℝ → ℝ) (n : ι) (v : ℝ × ℝ × ℝ) :
    (Homeomorph.prodAssoc ℝ ℝ ℝ).symm (spatialRBMap L α Q n v) =
      rbSkewMap (L n) (α n) (Q n) ((Homeomorph.prodAssoc ℝ ℝ ℝ).symm v) := rfl

/-- Subdivided-rectangle planar subdomain maps $L_n(u_1, u_2) := (\frac{1}{2} u_1 + n, u_2)$
($n \in \{0, 1\}$) on $[0, 2] \times [0, 1]$. -/
@[expose]
noncomputable def rbTwoPiecePlanarMap (n : Fin 2) (u : ℝ × ℝ) : ℝ × ℝ :=
  ((1 / 2 : ℝ) * u.1 + (n : ℝ), u.2)

lemma rbTwoPiecePlanarMap_def :
    rbTwoPiecePlanarMap = fun (n : Fin 2) (u : ℝ × ℝ) ↦ ((1 / 2 : ℝ) * u.1 + (n : ℝ), u.2) := rfl

@[simp, grind =] lemma rbTwoPiecePlanarMap_apply (n : Fin 2) (u : ℝ × ℝ) :
    rbTwoPiecePlanarMap n u = ((1 / 2 : ℝ) * u.1 + (n : ℝ), u.2) := rfl

/-- Inverse maps $L_n^{-1}(x_1, x_2) := (2(x_1 - n), x_2)$ for `Dynamics.rbTwoPiecePlanarMap`. -/
@[expose]
def rbTwoPiecePlanarInvMap (n : Fin 2) (x : ℝ × ℝ) : ℝ × ℝ := (2 * (x.1 - (n : ℝ)), x.2)

lemma rbTwoPiecePlanarInvMap_def :
    rbTwoPiecePlanarInvMap = fun (n : Fin 2) (x : ℝ × ℝ) ↦ (2 * (x.1 - (n : ℝ)), x.2) := rfl

@[simp, grind =] lemma rbTwoPiecePlanarInvMap_apply (n : Fin 2) (x : ℝ × ℝ) :
    rbTwoPiecePlanarInvMap n x = (2 * (x.1 - (n : ℝ)), x.2) := rfl

/-- Vertical edge interpolation locus $R := \{0, 1, 2\} \times [0, 1] \subseteq [0, 2] \times
[0, 1]$. -/
@[expose]
def rbTwoPiecePlanarInterpSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ p.2 ∈ Icc (0 : ℝ) 1}

lemma rbTwoPiecePlanarInterpSet_def :
    rbTwoPiecePlanarInterpSet =
      {p : ℝ × ℝ | (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ p.2 ∈ Icc (0 : ℝ) 1} := rfl

@[simp, grind =] lemma mem_rbTwoPiecePlanarInterpSet_iff {p : ℝ × ℝ} :
    p ∈ rbTwoPiecePlanarInterpSet ↔ (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 2) ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

private lemma rbTwoPiecePlanar_branch_eq_fst {α : Fin 2 → ℝ} {Q : Fin 2 → ℝ × ℝ → ℝ}
    (hQ : ∀ n (u : ℝ × ℝ), α n * u.1 + Q n u = (1 / 2 : ℝ) * u.1 + (n : ℝ)) {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ rbTwoPiecePlanarInterpSet, f p = p.1) (n : Fin 2) {x : ℝ × ℝ}
    (hx_int : x ∈ rbTwoPiecePlanarInterpSet)
    (hx_sub : x ∈ rbTwoPiecePlanarMap n '' (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1)) :
    rbBranch (rbTwoPiecePlanarInvMap n) (α n) (Q n) f x = x.1 := by
  rcases hx_sub with ⟨u, ⟨⟨hu0, hu2⟩, hu_snd⟩, hux⟩
  rw [rbTwoPiecePlanarMap_apply] at hux; obtain ⟨hx1, hx2⟩ := Prod.ext_iff.mp hux
  have hinv : rbTwoPiecePlanarInvMap n x = u := by
    rw [rbTwoPiecePlanarInvMap_apply]; exact Prod.ext (by linarith) hx2.symm
  have hu_int : u ∈ rbTwoPiecePlanarInterpSet := by
    rw [mem_rbTwoPiecePlanarInterpSet_iff] at hx_int ⊢; refine ⟨?_, hu_snd⟩
    rcases Fin.exists_fin_two.mp ⟨n, rfl⟩ with rfl | rfl <;>
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at hx1
    · rcases hx_int.1 with h0 | h1 | h2 <;>
        [exact Or.inl (by linarith); exact Or.inr (Or.inr (by linarith)); linarith]
    · rcases hx_int.1 with h0 | h1 | h2 <;>
        [linarith; exact Or.inl (by linarith); exact Or.inr (Or.inr (by linarith))]
  simp only [rbBranch_apply, rbVerticalMap_apply, hinv, hf u hu_int, smul_eq_mul]; linarith [hQ n u]

private lemma isRBCompatible_rbTwoPiecePlanar_of_eq {α : Fin 2 → ℝ} {Q : Fin 2 → ℝ × ℝ → ℝ}
    (hQ_cont : ∀ n, ContinuousOn (Q n) (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1))
    (hQ : ∀ n (u : ℝ × ℝ), α n * u.1 + Q n u = (1 / 2 : ℝ) * u.1 + (n : ℝ)) :
    IsRBCompatible (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) rbTwoPiecePlanarMap rbTwoPiecePlanarInvMap
      rbTwoPiecePlanarInterpSet Prod.fst α Q := by
  have h_inv : ∀ i : Fin 2, ∀ u ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1,
      rbTwoPiecePlanarInvMap i (rbTwoPiecePlanarMap i u) = u := fun i u _ ↦ by
    ext; · simp only [rbTwoPiecePlanarMap_apply, rbTwoPiecePlanarInvMap_apply]; ring
    · rfl
  rw [isRBCompatible_iff]
  refine ⟨⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    isCompact_Icc.prod isCompact_Icc, ?_, ⟨Prod.fst, continuousOn_fst, fun _ _ ↦ rfl⟩, ?_,
    fun _ ↦ by rw [rbTwoPiecePlanarMap_def]; fun_prop,
    fun _ ↦ by rw [rbTwoPiecePlanarInvMap_def]; fun_prop,
    h_inv, hQ_cont, ?_, fun _ hf n _ hp hn ↦ rbTwoPiecePlanar_branch_eq_fst hQ hf n hp hn⟩
  · intro p hp; refine ⟨?_, hp.2⟩
    rcases hp.1 with h0 | h1 | h2 <;> exact ⟨by linarith, by linarith⟩
  · ext ⟨x₁, x₂⟩
    simp only [mem_iUnion, mem_image, Prod.exists, mem_prod, mem_Icc, rbTwoPiecePlanarMap_apply,
      Prod.mk.injEq]
    refine ⟨?_, fun ⟨⟨hx0, hx2⟩, hx₂0, hx₂1⟩ ↦ ?_⟩
    · rintro ⟨n, a, _, ⟨⟨ha0, ha2⟩, hb0, hb1⟩, hax, rfl⟩; refine ⟨?_, hb0, hb1⟩
      rcases Fin.exists_fin_two.mp ⟨n, rfl⟩ with rfl | rfl <;>
        simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at hax <;>
        exact ⟨by linarith, by linarith⟩
    · by_cases hx1 : x₁ ≤ 1
      · exact ⟨0, 2 * x₁, x₂, ⟨⟨by linarith, by linarith⟩, hx₂0, hx₂1⟩,
          by simp only [Fin.val_zero, Nat.cast_zero]; ring, rfl⟩
      · exact ⟨1, 2 * (x₁ - 1), x₂, ⟨⟨by linarith, by linarith⟩, hx₂0, hx₂1⟩,
          by simp only [Fin.val_one, Nat.cast_one]; ring, rfl⟩
  · intro f hf m n x hm hn
    rcases eq_or_ne m n with rfl | hmn; · rfl
    have hx_int : x ∈ rbTwoPiecePlanarInterpSet := by
      rcases hm with ⟨u, ⟨⟨hu0, hu2⟩, hu_snd⟩, hux⟩; rcases hn with ⟨v, ⟨⟨hv0, hv2⟩, _⟩, hvx⟩
      rw [rbTwoPiecePlanarMap_apply] at hux hvx
      obtain ⟨hux1, hux2⟩ := Prod.ext_iff.mp hux; obtain ⟨hvx1, _⟩ := Prod.ext_iff.mp hvx
      refine ⟨Or.inr (Or.inl ?_), hux2 ▸ hu_snd⟩
      rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨n, rfl⟩ with rfl | rfl
      · exact absurd rfl hmn
      · simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at hux1 hvx1; linarith
      · simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at hux1 hvx1; linarith
      · exact absurd rfl hmn
    exact (rbTwoPiecePlanar_branch_eq_fst hQ hf m hx_int hm).trans
      (rbTwoPiecePlanar_branch_eq_fst hQ hf n hx_int hn).symm

/-- Compatible planar system on $[0, 2] \times [0, 1]$ with $R = \{0, 1, 2\} \times [0, 1]$,
$z_0 = \mathrm{fst}$, $\alpha_n = 1 / 2$, and $Q_n(u) = n$. -/
theorem isRBCompatible_rbTwoPiecePlanar :
    IsRBCompatible (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) rbTwoPiecePlanarMap rbTwoPiecePlanarInvMap
      rbTwoPiecePlanarInterpSet Prod.fst (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun (n : Fin 2) (_ : ℝ × ℝ) ↦ (n : ℝ)) :=
  isRBCompatible_rbTwoPiecePlanar_of_eq (fun _ ↦ continuousOn_const) (fun _ _ ↦ rfl)

/-- On $[0, 2] \times [0, 1]$, the bivariate FIF of `Dynamics.isRBCompatible_rbTwoPiecePlanar`
equals `Prod.fst`. -/
theorem fif_rbTwoPiecePlanar_eq_fst {x : ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) :
    isRBCompatible_rbTwoPiecePlanar.fif isRBVerticallyContractive_rbTwoBranch x = x.1 :=
  (isRBCompatible_rbTwoPiecePlanar.eqOn_fif_of_functional_eq isRBVerticallyContractive_rbTwoBranch
    continuousOn_fst (fun _ _ ↦ rfl) (fun _ _ _ ↦ by simp)).symm hx

/-- Existence of a planar system satisfying both `Dynamics.IsRBCompatible` and
`Dynamics.IsRBVerticallyContractive`. -/
theorem exists_planar_isRBCompatible_and_contractive :
    ∃ (D : Set (ℝ × ℝ)) (L Linv : Fin 2 → ℝ × ℝ → ℝ × ℝ) (R : Set (ℝ × ℝ)) (z₀ : ℝ × ℝ → ℝ)
      (α : Fin 2 → ℝ) (Q : Fin 2 → ℝ × ℝ → ℝ),
      IsRBCompatible D L Linv R z₀ α Q ∧ IsRBVerticallyContractive α :=
  ⟨Icc 0 2 ×ˢ Icc 0 1, rbTwoPiecePlanarMap, rbTwoPiecePlanarInvMap, rbTwoPiecePlanarInterpSet,
    Prod.fst, _, _, isRBCompatible_rbTwoPiecePlanar, isRBVerticallyContractive_rbTwoBranch⟩

/-- Planar system with $\alpha_n = 2$ and $Q_n(u_1, u_2) = -\frac{3}{2} u_1 + n$ that is
compatible on $[0, 2] \times [0, 1]$ while failing vertical contractivity. -/
theorem isRBCompatible_rbTwoPiecePlanarExpanding :
    IsRBCompatible (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) rbTwoPiecePlanarMap rbTwoPiecePlanarInvMap
      rbTwoPiecePlanarInterpSet Prod.fst (fun _ : Fin 2 ↦ (2 : ℝ))
      (fun (n : Fin 2) (u : ℝ × ℝ) ↦ -(3 / 2 : ℝ) * u.1 + (n : ℝ)) :=
  isRBCompatible_rbTwoPiecePlanar_of_eq (fun _ ↦ by fun_prop) (fun _ _ ↦ by ring)

/-- On planar domains, `Dynamics.IsRBCompatible` does not imply
`Dynamics.IsRBVerticallyContractive`. -/
theorem exists_planar_isRBCompatible_and_not_contractive :
    ∃ (D : Set (ℝ × ℝ)) (L Linv : Fin 2 → ℝ × ℝ → ℝ × ℝ) (R : Set (ℝ × ℝ)) (z₀ : ℝ × ℝ → ℝ)
      (α : Fin 2 → ℝ) (Q : Fin 2 → ℝ × ℝ → ℝ),
      IsRBCompatible D L Linv R z₀ α Q ∧ ¬ IsRBVerticallyContractive α :=
  ⟨Icc 0 2 ×ˢ Icc 0 1, rbTwoPiecePlanarMap, rbTwoPiecePlanarInvMap, rbTwoPiecePlanarInterpSet,
    Prod.fst, _, _, isRBCompatible_rbTwoPiecePlanarExpanding,
    not_isRBVerticallyContractive_rbTwoBranchExpanding⟩

/-- The shifted planar system $Q_n(u) = n + 1$ with $\alpha_n = 1 / 2$ violates
`Dynamics.IsRBCompatible` at $(0, 0) \in R \cap D_0$. -/
theorem not_isRBCompatible_rbTwoPiecePlanarShifted :
    ¬ IsRBCompatible (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) rbTwoPiecePlanarMap rbTwoPiecePlanarInvMap
        rbTwoPiecePlanarInterpSet Prod.fst (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        (fun (n : Fin 2) (_ : ℝ × ℝ) ↦ (n : ℝ) + 1) := fun h ↦ by
  have h0_sub : ((0 : ℝ), (0 : ℝ)) ∈
      rbTwoPiecePlanarMap 0 '' (Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) :=
    ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by simp⟩
  have hval := h.branch_interp (f := Prod.fst) (fun _ _ ↦ rfl)
    ⟨Or.inl rfl, ⟨by norm_num, by norm_num⟩⟩ h0_sub
  norm_num [rbBranch_apply, rbVerticalMap_apply] at hval

/-- On planar domains, `Dynamics.IsRBVerticallyContractive` does not imply
`Dynamics.IsRBCompatible`. -/
theorem exists_planar_contractive_and_not_isRBCompatible :
    ∃ (D : Set (ℝ × ℝ)) (L Linv : Fin 2 → ℝ × ℝ → ℝ × ℝ) (R : Set (ℝ × ℝ)) (z₀ : ℝ × ℝ → ℝ)
      (α : Fin 2 → ℝ) (Q : Fin 2 → ℝ × ℝ → ℝ),
      IsRBVerticallyContractive α ∧ ¬ IsRBCompatible D L Linv R z₀ α Q :=
  ⟨Icc 0 2 ×ˢ Icc 0 1, rbTwoPiecePlanarMap, rbTwoPiecePlanarInvMap, rbTwoPiecePlanarInterpSet,
    Prod.fst, _, _, isRBVerticallyContractive_rbTwoBranch,
    not_isRBCompatible_rbTwoPiecePlanarShifted⟩

end BivariateSpatialMapsAndWitnesses

section BivariateSpatialGraphAttractor

open Set TopologicalSpace

namespace IsRBCompatible

variable {ι : Type*} [Finite ι] {D : Set (ℝ × ℝ)} {L Linv : ι → ℝ × ℝ → ℝ × ℝ}
  {R : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ → ℝ} {α : ι → ℝ} {Q : ι → ℝ × ℝ → ℝ}
/-- Spatial graph $G_2 := \{(u_1, u_2, f(u_1, u_2)) \mid (u_1, u_2) \in D\} \subseteq
\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ of `hcompat.fif hα`. -/
@[expose]
noncomputable def spatialFIFGraph (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : Set (ℝ × ℝ × ℝ) :=
  (fun u : ℝ × ℝ ↦ (u.1, u.2, hcompat.fif hα u)) '' D

lemma spatialFIFGraph_def (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) :
    hcompat.spatialFIFGraph hα = (fun u : ℝ × ℝ ↦ (u.1, u.2, hcompat.fif hα u)) '' D := rfl

lemma mem_spatialFIFGraph_iff (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) {v : ℝ × ℝ × ℝ} :
    v ∈ hcompat.spatialFIFGraph hα ↔ ∃ u ∈ D, (u.1, u.2, hcompat.fif hα u) = v :=
  mem_image _ _ _

/-- Under `Homeomorph.prodAssoc ℝ ℝ ℝ`, `hcompat.spatialFIFGraph hα` is the image of
`hcompat.fifGraph hα`. -/
theorem spatialFIFGraph_eq_prodAssoc_image (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) :
    hcompat.spatialFIFGraph hα = Homeomorph.prodAssoc ℝ ℝ ℝ '' hcompat.fifGraph hα := by
  rw [spatialFIFGraph_def, hcompat.fifGraph_def hα, ← image_comp]; rfl

/-- Compactness of `hcompat.spatialFIFGraph hα` in $\mathbb{R} \times \mathbb{R} \times
\mathbb{R}$. -/
theorem isCompact_spatialFIFGraph (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : IsCompact (hcompat.spatialFIFGraph hα) :=
  hcompat.spatialFIFGraph_eq_prodAssoc_image hα ▸
    (hcompat.isCompact_fifGraph hα).image (Homeomorph.prodAssoc ℝ ℝ ℝ).continuous

/-- Nonemptiness of `hcompat.spatialFIFGraph hα`. -/
theorem nonempty_spatialFIFGraph (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : (hcompat.spatialFIFGraph hα).Nonempty :=
  hcompat.spatialFIFGraph_eq_prodAssoc_image hα ▸ (hcompat.nonempty_fifGraph hα).image _

/-- Spatial graph self-affinity $\bigcup_{n \in \iota} w_n(G_2) = G_2$ under
`Dynamics.spatialRBMap`. -/
theorem iUnion_spatialRBMap_spatialFIFGraph_eq (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) :
    (⋃ n : ι, spatialRBMap L α Q n '' hcompat.spatialFIFGraph hα) = hcompat.spatialFIFGraph hα := by
  have hcomm (n : ι) : spatialRBMap L α Q n '' hcompat.spatialFIFGraph hα =
      Homeomorph.prodAssoc ℝ ℝ ℝ '' (rbSkewMap (L n) (α n) (Q n) '' hcompat.fifGraph hα) := by
    rw [hcompat.spatialFIFGraph_eq_prodAssoc_image hα, ← image_comp, ← image_comp]; rfl
  simp_rw [hcomm, ← image_iUnion, hcompat.iUnion_rbSkewMap_fifGraph_eq hα,
    ← hcompat.spatialFIFGraph_eq_prodAssoc_image hα]

/-- Compact spatial graph `hcompat.spatialFIFGraph hα` bundled in
`TopologicalSpace.NonemptyCompacts (ℝ × ℝ × ℝ)`. -/
@[expose]
noncomputable def spatialGraphCompacts (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) : NonemptyCompacts (ℝ × ℝ × ℝ) :=
  ⟨⟨hcompat.spatialFIFGraph hα, hcompat.isCompact_spatialFIFGraph hα⟩,
    hcompat.nonempty_spatialFIFGraph hα⟩

lemma spatialGraphCompacts_def (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) :
    hcompat.spatialGraphCompacts hα =
      ⟨⟨hcompat.spatialFIFGraph hα, hcompat.isCompact_spatialFIFGraph hα⟩,
        hcompat.nonempty_spatialFIFGraph hα⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_spatialGraphCompacts
    (hcompat : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α) :
    (hcompat.spatialGraphCompacts hα : Set (ℝ × ℝ × ℝ)) = hcompat.spatialFIFGraph hα := rfl

/-- Whenever a hyperbolic IFS $w$ on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ agrees
pointwise with `Dynamics.spatialRBMap L α Q`, `hcompat.spatialGraphCompacts hα` equals
`hw.attractor`. -/
theorem spatialGraphCompacts_eq_attractor [Nonempty ι]
    (hcompat : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α)
    {w : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hw_eq : ∀ n v, w n v = spatialRBMap L α Q n v)
    (hw : IsHyperbolicIFS w) : hcompat.spatialGraphCompacts hα = hw.attractor := by
  have heq : hcompat.spatialGraphCompacts hα =
      (hcompat.graphCompacts hα).map (Homeomorph.prodAssoc ℝ ℝ ℝ)
        (Homeomorph.prodAssoc ℝ ℝ ℝ).continuous :=
    NonemptyCompacts.ext (hcompat.spatialFIFGraph_eq_prodAssoc_image hα)
  rw [heq]
  exact hcompat.map_symm_graphCompacts_eq_attractor hα (Homeomorph.prodAssoc ℝ ℝ ℝ).symm
    (fun n v ↦ by rw [hw_eq n v, prodAssoc_symm_spatialRBMap]) hw

/-- When `Dynamics.spatialRBMap L α Q` is hyperbolic on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$, its attractor equals
`hcompat.spatialGraphCompacts hα`. -/
theorem attractor_spatialRBMap_eq [Nonempty ι] (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) (hw : IsHyperbolicIFS (spatialRBMap L α Q)) :
    hw.attractor = hcompat.spatialGraphCompacts hα :=
  (hcompat.spatialGraphCompacts_eq_attractor hα (fun _ _ ↦ rfl) hw).symm

/-- Projecting `hcompat.weightedGraphCompacts hα γ` from `Dynamics.WeightedSkewProd (ℝ × ℝ) ℝ γ`
($\gamma > 0$) to $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ yields
`hcompat.spatialFIFGraph hα`. -/
theorem prodAssoc_toProd_image_weightedGraphCompacts (hcompat : IsRBCompatible D L Linv R z₀ α Q)
    (hα : IsRBVerticallyContractive α) (γ : ℝ) [Fact (0 < γ)] :
    (fun u : WeightedSkewProd (ℝ × ℝ) ℝ γ ↦ Homeomorph.prodAssoc ℝ ℝ ℝ u.toProd) ''
        (hcompat.weightedGraphCompacts hα γ : Set (WeightedSkewProd (ℝ × ℝ) ℝ γ)) =
      hcompat.spatialFIFGraph hα := by
  rw [hcompat.coe_weightedGraphCompacts hα γ, ← image_comp]
  exact (hcompat.spatialFIFGraph_eq_prodAssoc_image hα).symm

/-- Whenever a hyperbolic IFS $w$ on `Dynamics.WeightedSkewProd (ℝ × ℝ) ℝ γ` ($\gamma > 0$) agrees
pointwise with `Dynamics.rbWeightedSkewMap γ (L n) (α n) (Q n)`, its attractor equals
`hcompat.weightedGraphCompacts hα γ`. -/
theorem weightedGraphCompacts_eq_attractor_of_eq [Nonempty ι]
    (hcompat : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α)
    {γ : ℝ} [Fact (0 < γ)]
    {w : ι → WeightedSkewProd (ℝ × ℝ) ℝ γ → WeightedSkewProd (ℝ × ℝ) ℝ γ}
    (hw_eq : ∀ n u, w n u = rbWeightedSkewMap γ (L n) (α n) (Q n) u) (hw : IsHyperbolicIFS w) :
    hcompat.weightedGraphCompacts hα γ = hw.attractor :=
  hcompat.map_symm_graphCompacts_eq_attractor hα
    (WeightedSkewProd.homeomorphProd (ℝ × ℝ) ℝ γ) (fun n u ↦ by simp [hw_eq n u]) hw

/-- Projecting the attractor of any hyperbolic IFS on `Dynamics.WeightedSkewProd (ℝ × ℝ) ℝ γ`
($\gamma > 0$) agreeing with `Dynamics.rbWeightedSkewMap γ (L n) (α n) (Q n)` to
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ recovers `hcompat.spatialFIFGraph hα`. -/
theorem prodAssoc_toProd_image_attractor_eq_spatialFIFGraph [Nonempty ι]
    (hcompat : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α)
    {γ : ℝ} [Fact (0 < γ)]
    {w : ι → WeightedSkewProd (ℝ × ℝ) ℝ γ → WeightedSkewProd (ℝ × ℝ) ℝ γ}
    (hw_eq : ∀ n u, w n u = rbWeightedSkewMap γ (L n) (α n) (Q n) u) (hw : IsHyperbolicIFS w) :
    (fun u : WeightedSkewProd (ℝ × ℝ) ℝ γ ↦ Homeomorph.prodAssoc ℝ ℝ ℝ u.toProd) ''
        (hw.attractor : Set (WeightedSkewProd (ℝ × ℝ) ℝ γ)) =
      hcompat.spatialFIFGraph hα := by
  rw [← hcompat.weightedGraphCompacts_eq_attractor_of_eq hα hw_eq hw,
    hcompat.prodAssoc_toProd_image_weightedGraphCompacts hα γ]

/-- When `fun n ↦ rbWeightedSkewMap γ (L n) (α n) (Q n)` is hyperbolic on
`Dynamics.WeightedSkewProd (ℝ × ℝ) ℝ γ` ($\gamma > 0$), projecting its attractor to
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ recovers `hcompat.spatialFIFGraph hα`. -/
theorem prodAssoc_toProd_image_rbWeightedSkewMap_attractor [Nonempty ι]
    (hcompat : IsRBCompatible D L Linv R z₀ α Q) (hα : IsRBVerticallyContractive α)
    {γ : ℝ} [Fact (0 < γ)]
    (hw : IsHyperbolicIFS (fun n ↦ rbWeightedSkewMap γ (L n) (α n) (Q n))) :
    (fun u : WeightedSkewProd (ℝ × ℝ) ℝ γ ↦ Homeomorph.prodAssoc ℝ ℝ ℝ u.toProd) ''
        (hw.attractor : Set (WeightedSkewProd (ℝ × ℝ) ℝ γ)) =
      hcompat.spatialFIFGraph hα :=
  hcompat.prodAssoc_toProd_image_attractor_eq_spatialFIFGraph hα (fun _ _ ↦ rfl) hw

end IsRBCompatible

end BivariateSpatialGraphAttractor

end Dynamics
