module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplotopalMorse
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic

/-!
# Gradient Vector Fields on Collapsible Simplicial Complexes

Every collapsible pre-abstract simplicial complex `K` admits a discrete gradient vector field on
its `1`-block simplotopal complex `K.toSimplotopalComplex` whose sole critical cell is a single
`0`-dimensional vertex.

## Main declarations

- `PreAbstractSimplicialComplex.Collapsible.exists_gradientVectorField_unique_crit`: existence of a
  gradient vector field with a unique critical `0`-cell on any collapsible simplicial complex.

## References

- R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145.
- C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 3.
-/

@[expose] public section

noncomputable section

universe u

namespace PreAbstractSimplicialComplex

open Simplotopal

private def singletonSimplotope {ι : Type u} (s : Finset ι) (hs : s.Nonempty) :
    Simplotope (fun _ : Fin 1 ↦ ι) where
  cells _ := s
  nonempty_cells _ := hs

private theorem singletonSimplotope_inj {ι : Type u} {s t : Finset ι}
    {hs : s.Nonempty} {ht : t.Nonempty} :
    singletonSimplotope s hs = singletonSimplotope t ht ↔ s = t := by
  refine ⟨fun h ↦ congrArg (fun x ↦ x.cells 0) h, fun h ↦ ?_⟩
  subst h; rfl

private theorem card_add_one_of_covBy {ι : Type u} {s t : Finset ι} (hcov : s ⋖ t) :
    s.card + 1 = t.card := by
  classical
  obtain ⟨x, hx_mem, hx_not⟩ := Finset.exists_of_ssubset hcov.lt
  have hsub : insert x s ⊆ t := Finset.insert_subset hx_mem hcov.le
  have hlt1 : s < insert x s := Finset.ssubset_insert hx_not
  have heq : insert x s = t := by
    rcases eq_or_lt_of_le hsub with h | h
    · exact h
    · exact absurd h (hcov.2 hlt1)
  rw [← heq, Finset.card_insert_of_notMem hx_not]

private theorem singletonSimplotope_isFacet_of_covBy {ι : Type u} {s t : Finset ι}
    {hs : s.Nonempty} {ht : t.Nonempty} (hcov : s ⋖ t) :
    (singletonSimplotope s hs).IsFacet (singletonSimplotope t ht) := by
  refine ⟨fun b ↦ by fin_cases b; exact hcov.le, ?_⟩
  have hcard : s.card + 1 = t.card := card_add_one_of_covBy hcov
  have hs1 : 1 ≤ s.card := Finset.card_pos.mpr hs
  have ht1 : 1 ≤ t.card := Finset.card_pos.mpr ht
  rw [Simplotope.dim_def, Simplotope.dim_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Finset.sum_singleton]
  dsimp only [singletonSimplotope]
  omega

private theorem elementaryCollapsesTo_gradientVectorField {ι : Type u}
    {A B : _root_.PreAbstractSimplicialComplex ι} (hAB : ElementaryCollapsesTo A B)
    (𝒱B : B.toSimplotopalComplex.DiscreteVectorField)
    (hgradB : B.toSimplotopalComplex.IsGradientVectorField 𝒱B) :
    ∃ (𝒱A : A.toSimplotopalComplex.DiscreteVectorField),
      A.toSimplotopalComplex.IsGradientVectorField 𝒱A ∧
      ∀ (q : ℕ) (c : A.toSimplotopalComplex.Cell q),
        A.toSimplotopalComplex.IsCritical 𝒱A c.1 ↔
          ∃ (hcB : c.1.cells 0 ∈ B),
            B.toSimplotopalComplex.IsCritical 𝒱B
              (⟨c.1, hcB, c.2.2⟩ : B.toSimplotopalComplex.Cell q).1 := by
  obtain ⟨σ, τ, hfree, hcov, hmem⟩ := hAB.exists_pair
  have hσ_ne : σ.Nonempty := (A.isRelLowerSet_faces hfree.lower_mem).1
  have hτ_ne : τ.Nonempty := (A.isRelLowerSet_faces hfree.upper_mem).1
  let σ₀ := singletonSimplotope σ hσ_ne
  let τ₀ := singletonSimplotope τ hτ_ne
  have hσ_not_B : σ₀ ∉ B.toSimplotopalComplex := by
    intro h
    exact ((hmem σ).mp h).2.1 rfl
  have hτ_not_B : τ₀ ∉ B.toSimplotopalComplex := by
    intro h
    exact ((hmem τ).mp h).2.2 rfl
  have hστ_ne : σ₀ ≠ τ₀ := fun h ↦ hcov.ne (singletonSimplotope_inj.mp h)
  let 𝒱A : A.toSimplotopalComplex.DiscreteVectorField :=
    { pairs := insert (σ₀, τ₀) 𝒱B.pairs
      mem_left := by
        rintro a b (h | h)
        · injection h with ha _; subst ha; exact hfree.lower_mem
        · exact hAB.le (𝒱B.mem_left h)
      mem_right := by
        rintro a b (h | h)
        · injection h with _ hb; subst hb; exact hfree.upper_mem
        · exact hAB.le (𝒱B.mem_right h)
      isFacet := by
        rintro a b (h | h)
        · injection h with ha hb; subst ha hb
          exact singletonSimplotope_isFacet_of_covBy hcov
        · exact 𝒱B.isFacet h
      left_unique := by
        rintro a b₁ b₂ (h₁ | h₁) (h₂ | h₂)
        · injection h₁ with _ hb₁; injection h₂ with _ hb₂; exact hb₁.trans hb₂.symm
        · injection h₁ with ha _; subst ha; exact absurd (𝒱B.mem_left h₂) hσ_not_B
        · injection h₂ with ha _; subst ha; exact absurd (𝒱B.mem_left h₁) hσ_not_B
        · exact 𝒱B.left_unique h₁ h₂
      right_unique := by
        rintro a₁ a₂ b (h₁ | h₁) (h₂ | h₂)
        · injection h₁ with ha₁ _; injection h₂ with ha₂ _; exact ha₁.trans ha₂.symm
        · injection h₁ with _ hb; subst hb; exact absurd (𝒱B.mem_right h₂) hτ_not_B
        · injection h₂ with _ hb; subst hb; exact absurd (𝒱B.mem_right h₁) hτ_not_B
        · exact 𝒱B.right_unique h₁ h₂
      disjoint_left_right := by
        rintro x y z (h₁ | h₁) (h₂ | h₂)
        · injection h₁ with _ hy₁; injection h₂ with hy₂ _; exact hστ_ne (hy₂.symm.trans hy₁)
        · injection h₁ with _ hy₁; subst hy₁; exact absurd (𝒱B.mem_left h₂) hτ_not_B
        · injection h₂ with hy₂ _; subst hy₂; exact absurd (𝒱B.mem_right h₁) hσ_not_B
        · exact 𝒱B.disjoint_left_right h₁ h₂ }
  refine ⟨𝒱A, ?_, ?_⟩
  · intro q P ⟨r, hr1, hup0⟩
    have hr_lt := r.2
    have hno_top : ∀ j : Fin P.len, (P.up j.succ).1 ≠ τ₀ := by
      intro j htop
      have hpj : ((P.down j).1, τ₀) ∈ 𝒱A.pairs := htop ▸ P.paired j
      have hdj : (P.down j).1 = σ₀ := 𝒱A.right_unique hpj (Set.mem_insert _ _)
      have hsub : σ ⊆ (P.up j.castSucc).1.cells 0 := by
        have := P.step_le j 0
        simpa [hdj, σ₀, singletonSimplotope] using this
      have hup_mem : (P.up j.castSucc).1.cells 0 ∈ A := (P.up j.castSucc).2.1
      rcases hfree.eq_lower_or_eq_upper hup_mem hsub with heqσ | heqτ
      · have hdim1 := (P.up j.castSucc).2.2
        have hdim2 : (P.up j.castSucc).1.dim = σ₀.dim := by
          rw [Simplotope.dim_def, Simplotope.dim_def, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Finset.sum_singleton, heqσ]
          rfl
        have hdim3 := (singletonSimplotope_isFacet_of_covBy (hs := hσ_ne) (ht := hτ_ne) hcov).2
        have hdim4 : τ₀.dim = q + 1 := htop ▸ (P.up j.succ).2.2
        dsimp only [σ₀, τ₀] at hdim2 hdim3 hdim4
        rw [hdim1] at hdim2
        omega
      · have hup_eq : (P.up j.castSucc).1 = τ₀ := by
          refine Simplotope.ext (funext fun b ↦ ?_)
          fin_cases b; exact heqτ
        exact P.step_not_paired j (by rw [hdj, hup_eq]; exact Set.mem_insert _ _)
    have hup_ne : ∀ i : Fin (P.len + 1), (P.up i).1 ≠ τ₀ := by
      intro i
      refine Fin.cases ?_ hno_top i
      have hr_pos : 0 < r.1 := by omega
      have hr_eq : r = (⟨r.1 - 1, by omega⟩ : Fin P.len).succ := by ext; simp; omega
      rw [hup0, hr_eq]
      exact hno_top ⟨r.1 - 1, by omega⟩
    have hdown_B : ∀ j : Fin P.len, ((P.down j).1, (P.up j.succ).1) ∈ 𝒱B.pairs := by
      intro j
      rcases P.paired j with h | h
      · injection h with _ h2
        exact absurd h2 (hup_ne j.succ)
      · exact h
    have hup_B : ∀ i : Fin (P.len + 1), (P.up i).1 ∈ B.toSimplotopalComplex := by
      intro i
      refine Fin.cases ?_ (fun j ↦ 𝒱B.mem_right (hdown_B j)) i
      have hr_pos : 0 < r.1 := by omega
      have hr_eq : r = (⟨r.1 - 1, by omega⟩ : Fin P.len).succ := by ext; simp; omega
      rw [hup0, hr_eq]
      exact 𝒱B.mem_right (hdown_B ⟨r.1 - 1, by omega⟩)
    let PB : B.toSimplotopalComplex.Trajectory 𝒱B q :=
      { len := P.len
        up i := ⟨(P.up i).1, hup_B i, (P.up i).2.2⟩
        down j := ⟨(P.down j).1, 𝒱B.mem_left (hdown_B j), (P.down j).2.2⟩
        paired := hdown_B
        step_le := P.step_le
        step_not_paired j hmemB := P.step_not_paired j (Set.mem_insert_of_mem _ hmemB) }
    refine hgradB q PB ⟨r, hr1, ?_⟩
    exact Subtype.ext (congrArg (fun x : A.toSimplotopalComplex.Cell (q + 1) ↦ x.1) hup0)
  · intro q c
    have hcA : c.1.cells 0 ∈ A := c.2.1
    by_cases hσc : c.1.cells 0 = σ
    · have hceq : c.1 = σ₀ := Simplotope.ext (funext fun b ↦ by fin_cases b; exact hσc)
      refine ⟨fun hc ↦ ?_, fun ⟨hcB, _⟩ ↦ absurd hσc ((hmem (c.1.cells 0)).mp hcB).2.1⟩
      exfalso
      have h2 := hc.2 τ₀
      dsimp only [𝒱A] at h2
      rw [hceq] at h2
      exact h2 (Set.mem_insert _ _)
    · by_cases hτc : c.1.cells 0 = τ
      · have hceq : c.1 = τ₀ := Simplotope.ext (funext fun b ↦ by fin_cases b; exact hτc)
        refine ⟨fun hc ↦ ?_, fun ⟨hcB, _⟩ ↦ absurd hτc ((hmem (c.1.cells 0)).mp hcB).2.2⟩
        exfalso
        have h1 := hc.1 σ₀
        dsimp only [𝒱A] at h1
        rw [hceq] at h1
        exact h1 (Set.mem_insert _ _)
      · have hcB : c.1.cells 0 ∈ B := (hmem (c.1.cells 0)).mpr ⟨hcA, hσc, hτc⟩
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hcB, fun a ha ↦ h1 a (Set.mem_insert_of_mem _ ha),
          fun b hb ↦ h2 b (Set.mem_insert_of_mem _ hb)⟩, ?_⟩
        rintro ⟨_, h1, h2⟩
        refine ⟨?_, ?_⟩
        · rintro a (h | h)
          · injection h with _ hb; exact hτc (congrArg (fun x ↦ x.cells 0) hb)
          · exact h1 a h
        · rintro b (h | h)
          · injection h with ha _; exact hσc (congrArg (fun x ↦ x.cells 0) ha)
          · exact h2 b h

private theorem collapsesTo_gradientVectorField {ι : Type u}
    {K L : _root_.PreAbstractSimplicialComplex ι} (hKL : CollapsesTo K L) {v₀ : ι}
    (hv₀L : ({v₀} : Finset ι) ∈ L)
    (𝒱L : L.toSimplotopalComplex.DiscreteVectorField)
    (hgradL : L.toSimplotopalComplex.IsGradientVectorField 𝒱L)
    (hcritL : ∀ (q : ℕ) (c : L.toSimplotopalComplex.Cell q),
      L.toSimplotopalComplex.IsCritical 𝒱L c.1 ↔ q = 0 ∧ c.1.cells 0 = {v₀}) :
    ∃ (𝒱K : K.toSimplotopalComplex.DiscreteVectorField),
      K.toSimplotopalComplex.IsGradientVectorField 𝒱K ∧
      ∀ (q : ℕ) (c : K.toSimplotopalComplex.Cell q),
        K.toSimplotopalComplex.IsCritical 𝒱K c.1 ↔ q = 0 ∧ c.1.cells 0 = {v₀} := by
  induction hKL using CollapsesTo.trans_induction_on with
  | refl _ => exact ⟨𝒱L, hgradL, hcritL⟩
  | single hAB =>
    obtain ⟨𝒱A, hgradA, hcritA⟩ := elementaryCollapsesTo_gradientVectorField hAB 𝒱L hgradL
    refine ⟨𝒱A, hgradA, fun q c ↦ ?_⟩
    rw [hcritA]
    refine ⟨?_, ?_⟩
    · rintro ⟨hcB, hcritB⟩
      exact (hcritL q ⟨c.1, hcB, c.2.2⟩).mp hcritB
    · rintro ⟨hq, hsing⟩
      have hcB : c.1.cells 0 ∈ _ := hsing ▸ hv₀L
      exact ⟨hcB, (hcritL q ⟨c.1, hcB, c.2.2⟩).mpr ⟨hq, hsing⟩⟩
  | trans _ hLP ih1 ih2 =>
    obtain ⟨𝒱2, hgrad2, hcrit2⟩ := ih2 hv₀L 𝒱L hgradL hcritL
    exact ih1 (hLP.le hv₀L) 𝒱2 hgrad2 hcrit2

/-- Every collapsible pre-abstract simplicial complex `K` admits a discrete gradient vector field
on `K.toSimplotopalComplex` with a unique critical `0`-cell and no higher-dimensional critical
cells. -/
theorem Collapsible.exists_gradientVectorField_unique_crit {ι : Type u}
    {K : _root_.PreAbstractSimplicialComplex ι} (hcoll : K.Collapsible) :
    ∃ (v₀ : ι) (𝒱 : K.toSimplotopalComplex.DiscreteVectorField),
      K.toSimplotopalComplex.IsGradientVectorField 𝒱 ∧
      ({v₀} : Finset ι) ∈ K ∧
      ∀ (q : ℕ) (c : K.toSimplotopalComplex.Cell q),
        K.toSimplotopalComplex.IsCritical 𝒱 c.1 ↔ q = 0 ∧ c.1.cells 0 = {v₀} := by
  obtain ⟨v₀, hv₀⟩ := collapsible_iff.mp hcoll
  let 𝒱₀ :
      (_root_.PreAbstractSimplicialComplex.point v₀).toSimplotopalComplex.DiscreteVectorField :=
    { pairs := ∅
      mem_left := fun _ _ h ↦ False.elim h
      mem_right := fun _ _ h ↦ False.elim h
      isFacet := fun _ _ h ↦ False.elim h
      left_unique := fun _ _ _ h ↦ False.elim h
      right_unique := fun _ _ _ h ↦ False.elim h
      disjoint_left_right := fun _ _ _ h ↦ False.elim h }
  have hgrad₀ :
      (_root_.PreAbstractSimplicialComplex.point v₀).toSimplotopalComplex.IsGradientVectorField
        𝒱₀ := by
    intro q P ⟨r, hr1, _⟩
    have h0 : (P.up 0).1.dim = q + 1 := (P.up 0).2.2
    have hmem : (P.up 0).1.cells 0 = {v₀} := mem_point.mp (P.up 0).2.1
    have hdim : (P.up 0).1.dim = 0 := by
      rw [Simplotope.dim_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hmem,
        Finset.card_singleton]
    omega
  have hcrit₀ :
      ∀ (q : ℕ) (c : (_root_.PreAbstractSimplicialComplex.point v₀).toSimplotopalComplex.Cell q),
      (_root_.PreAbstractSimplicialComplex.point v₀).toSimplotopalComplex.IsCritical 𝒱₀ c.1 ↔
        q = 0 ∧ c.1.cells 0 = {v₀} := by
    intro q c
    have hmem : c.1.cells 0 = {v₀} := mem_point.mp c.2.1
    have hdim : c.1.dim = 0 := by
      rw [Simplotope.dim_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hmem,
        Finset.card_singleton]
    have hq : q = 0 := c.2.2.symm.trans hdim
    refine ⟨fun _ ↦ ⟨hq, hmem⟩, fun _ ↦ ⟨fun _ h ↦ h, fun _ h ↦ h⟩⟩
  obtain ⟨𝒱, hgrad, hcrit⟩ :=
    collapsesTo_gradientVectorField hv₀ (mem_point.mpr rfl) 𝒱₀ hgrad₀ hcrit₀
  exact ⟨v₀, 𝒱, hgrad, hv₀.le (mem_point.mpr rfl), hcrit⟩

end PreAbstractSimplicialComplex
