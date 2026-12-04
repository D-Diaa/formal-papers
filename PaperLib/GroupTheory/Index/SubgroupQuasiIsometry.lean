module

public import PaperLib.GroupTheory.Index.FiniteIndexRigidity

/-!
# Finite Generation and Cayley Quasi-Isometry of Finite-Index Subgroups

This module proves under standard Lean axioms that finite generation passes along finite-index
subgroups (`Group.fg_iff_of_finiteIndex`) and that the inclusion `H.subtype : H → G` of any
finite-index subgroup `H ≤ G` is a quasi-isometry between the Cayley word metrics induced by any
finite symmetric generating sets (`Group.exists_isQuasiIsometry_subtype_cayleyWordMetric`).

## Main declarations

- `Group.fg_iff_of_finiteIndex`: a finite-index subgroup `H ≤ G` is finitely generated if and only
  if `G` is finitely generated.
- `Group.exists_isQuasiIsometry_subtype_cayleyWordMetric`: the inclusion `H.subtype : H → G` of a
  finite-index subgroup is a quasi-isometry between the corresponding Cayley word metrics.
-/

public section

namespace Group

/-- A finite-index subgroup $H \le G$ is finitely generated if and only if $G$ is finitely
generated. -/
theorem fg_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    Group.FG H ↔ Group.FG G := by
  refine ⟨fun hH ↦ ?_, fun _ ↦ Subgroup.fg_of_index_ne_zero H⟩
  obtain ⟨S_H, hSH⟩ := @exists_isFiniteSymmGenSet H _ hH
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  refine Group.fg_iff.mpr ⟨(H.subtype '' S_H) ∪ Set.range (fun q : G ⧸ H ↦ q.out), ?_,
    (hSH.finite.image _).union (Set.finite_range _)⟩
  rw [eq_top_iff]; intro g _; let q : G ⧸ H := g
  have hmap : q.out⁻¹ * g ∈ Subgroup.closure (H.subtype '' S_H) := by
    rw [← MonoidHom.map_closure]
    exact Subgroup.mem_map.mpr ⟨⟨q.out⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩,
      by rw [hSH.closure_eq_top]; trivial, rfl⟩
  rw [show g = q.out * (q.out⁻¹ * g) by group]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨q, rfl⟩))
    (Subgroup.closure_mono Set.subset_union_left hmap)

/-- For any finite-index subgroup $H \le G$ and finite symmetric generating sets $S_H \subseteq H$
and $S \subseteq G$, the subgroup inclusion `H.subtype : H → G` is a quasi-isometry between the
corresponding Cayley word metrics. -/
theorem exists_isQuasiIsometry_subtype_cayleyWordMetric {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] {S_H : Set H} (hSH : IsFiniteSymmGenSet S_H) {S : Set G}
    (hS : IsFiniteSymmGenSet S) :
    ∃ L C : ℝ, @Metric.IsQuasiIsometry H G hSH.wordMetricSpace.toPseudoMetricSpace
      hS.wordMetricSpace.toPseudoMetricSpace L C H.subtype := by
  classical
  let rep : G → G := fun g ↦ if g ∈ H then 1 else ((g⁻¹ : G) : G ⧸ H).out⁻¹
  have hrep_mem : ∀ g : G, g * (rep g)⁻¹ ∈ H := fun g ↦ by
    by_cases hg : g ∈ H
    · simp [rep, hg]
    · simp only [rep, hg, ↓reduceIte, inv_inv]; simpa [mul_inv_rev] using
        H.inv_mem (QuotientGroup.eq.mp (QuotientGroup.out_eq' ((g⁻¹ : G) : G ⧸ H)))
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let Rfin : Finset G := {1} ∪ Finset.univ.image (fun q : G ⧸ H ↦ q.out⁻¹)
  have hrep_Rfin : ∀ g : G, rep g ∈ Rfin := fun g ↦ by
    by_cases hg : g ∈ H
    · simp [rep, hg, Rfin]
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨((g⁻¹ : G) : G ⧸ H), Finset.mem_univ _, by simp [rep, hg]⟩)
  let Tfin : Finset H := (Rfin ×ˢ hS.finite.toFinset ×ˢ Rfin).image
    (fun p ↦ if h : p.1 * p.2.1 * p.2.2⁻¹ ∈ H then ⟨_, h⟩ else 1)
  let M₁ : ℕ := (hSH.finite.toFinset.sup fun s ↦ cayleyWordLength S (s : G)) + 1
  let M₂ : ℕ := (Tfin.sup fun t ↦ cayleyWordLength S_H t) + 1
  let C₀ : ℕ := (Rfin.sup fun r ↦ cayleyWordLength S r) + 1
  have hup : ∀ (n : ℕ) (h : H), h ∈ cayleyBall S_H n → (h : G) ∈ cayleyBall S (M₁ * n) :=
    fun n ↦ by
      induction n with
      | zero => intro h hh; rw [cayleyBall_zero, Set.mem_singleton_iff] at hh; subst hh; simp
      | succ n ih =>
        intro h hh; rw [cayleyBall_succ] at hh; obtain ⟨u, hu, s, hs, rfl⟩ := hh
        have hsl : cayleyWordLength S (s : G) ≤ M₁ := (Finset.le_sup
          (f := fun s : H ↦ cayleyWordLength S (s : G))
          (hSH.finite.mem_toFinset.mpr hs)).trans (Nat.le_succ _)
        rw [Subgroup.coe_mul, mul_add, mul_one, cayleyBall_add]
        exact ⟨u, ih u hu, s, hS.cayleyWordLength_le_iff.mp hsl, rfl⟩
  have hdown : ∀ (n : ℕ) (g : G), g ∈ cayleyBall S n →
      cayleyWordLength S_H ⟨g * (rep g)⁻¹, hrep_mem g⟩ ≤ M₂ * n := fun n ↦ by
    induction n with
    | zero =>
      intro g hg; rw [cayleyBall_zero, Set.mem_singleton_iff] at hg; subst hg
      simp only [rep, H.one_mem, ↓reduceIte, inv_one, mul_one]
      change cayleyWordLength S_H (1 : H) ≤ _; rw [cayleyWordLength_one]; exact Nat.zero_le _
    | succ n ih =>
      intro g hg; rw [cayleyBall_succ] at hg; obtain ⟨a, ha, s, hs, rfl⟩ := hg
      let ha_el : H := ⟨a * (rep a)⁻¹, hrep_mem a⟩
      let hg_el : H := ⟨(a * s) * (rep (a * s))⁻¹, hrep_mem (a * s)⟩
      let t_el : H := ha_el⁻¹ * hg_el
      have htc : (t_el : G) = rep a * s * (rep (a * s))⁻¹ := by
        simp only [t_el, ha_el, hg_el, Subgroup.coe_mul, Subgroup.coe_inv]; group
      have htT : t_el ∈ Tfin := Finset.mem_image.mpr
        ⟨(rep a, s, rep (a * s)), Finset.mem_product.mpr ⟨hrep_Rfin a, Finset.mem_product.mpr
          ⟨hS.finite.mem_toFinset.mpr hs, hrep_Rfin (a * s)⟩⟩,
          by simp only [htc ▸ t_el.2, ↓reduceDIte]; exact Subtype.ext htc.symm⟩
      have htl : cayleyWordLength S_H t_el ≤ M₂ :=
        (Finset.le_sup (f := fun t : H ↦ cayleyWordLength S_H t) htT).trans (Nat.le_succ _)
      calc cayleyWordLength S_H hg_el = cayleyWordLength S_H (ha_el * t_el) := by simp [t_el]
        _ ≤ cayleyWordLength S_H ha_el + cayleyWordLength S_H t_el :=
          hSH.cayleyWordLength_mul_le _ _
        _ ≤ M₂ * n + M₂ := add_le_add (ih a ha) htl
        _ = M₂ * (n + 1) := by ring
  let L : ℝ := max (M₁ : ℝ) (M₂ : ℝ)
  have hL1 : 1 ≤ L :=
    le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
  refine ⟨L, (C₀ : ℝ), ⟨hL1, Nat.cast_nonneg C₀, fun h₁ h₂ ↦ ⟨?_, ?_⟩⟩, fun g ↦ ?_⟩
  · have hd := hdown _ _ (hS.mem_cayleyBall_cayleyWordLength ((h₁ : G)⁻¹ * h₂))
    have hm : (h₁ : G)⁻¹ * (h₂ : G) ∈ H := (h₁⁻¹ * h₂).2
    rw [show (⟨((h₁ : G)⁻¹ * h₂) * (rep ((h₁ : G)⁻¹ * h₂))⁻¹, hrep_mem _⟩ : H) = h₁⁻¹ * h₂
      from Subtype.ext (by simp [rep, hm])] at hd
    have hdr : (cayleyWordDist S_H h₁ h₂ : ℝ) ≤
        L * (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ) := by
      rw [cayleyWordDist_def, cayleyWordDist_def]
      exact (Nat.cast_le.mpr hd |>.trans_eq (Nat.cast_mul _ _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    change L⁻¹ * (cayleyWordDist S_H h₁ h₂ : ℝ) - (C₀ : ℝ) ≤
      (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ)
    linarith [(inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one hL1)).mpr hdr]
  · have hd := hS.cayleyWordLength_le_iff.mpr
      (hup _ (h₁⁻¹ * h₂) (hSH.mem_cayleyBall_cayleyWordLength _))
    have hdr : (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ) ≤
        L * (cayleyWordDist S_H h₁ h₂ : ℝ) := by
      rw [cayleyWordDist_def, cayleyWordDist_def]
      exact (Nat.cast_le.mpr hd |>.trans_eq (Nat.cast_mul _ _)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    change (cayleyWordDist S (h₁ : G) (h₂ : G) : ℝ) ≤
      L * (cayleyWordDist S_H h₁ h₂ : ℝ) + (C₀ : ℝ)
    linarith
  · refine ⟨⟨g * (rep g)⁻¹, hrep_mem g⟩, ?_⟩
    change (cayleyWordDist S (g * (rep g)⁻¹) g : ℝ) ≤ (C₀ : ℝ)
    rw [cayleyWordDist_def, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact_mod_cast
      (Finset.le_sup (f := fun r ↦ cayleyWordLength S r) (hrep_Rfin g)).trans (Nat.le_succ _)

end Group
