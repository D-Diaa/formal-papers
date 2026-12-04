/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.DefinableKL
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent

/-!
# Definable Infima, Fenchel Conjugates, and Polynomially Bounded Subdifferential Łojasiewicz Bounds

Extends `VariationalAnalysis.OMinimalDefinable` and `VariationalAnalysis` with:
- parametric fiber infimum closure (`Real.OMinimalStructure.isDefinableFun_parametric_sInf` and
  `VariationalAnalysis.OMinimalDefinable.isDefinableEReal_iInf`),
- finite-valued extraction (`VariationalAnalysis.OMinimalDefinable.isDefinableFun_toReal`),
- Legendre–Fenchel conjugate closure
  (`VariationalAnalysis.OMinimalDefinable.isDefinableEReal_fenchelConjugate`),
- neighborhood congruence invariance for local KL and Łojasiewicz properties
  (`VariationalAnalysis.hasLocalSubdiffKLAt_congr_nhds`,
  `VariationalAnalysis.hasSubdiffLojasiewiczAt_congr_nhds`), and
- strict Łojasiewicz exponent bounds `θ ∈ [1 / 2, 1)` for extended-real functionals definable in a
  polynomially bounded geometric o-minimal structure
  (`VariationalAnalysis.OMinimalDefinable.hasSubdiffLojasiewiczAt_of_isDefinableEReal`,
  `VariationalAnalysis.OMinimalDefinable.hasSubdiffLojasiewiczAt_of_isDefinableEReal_comp`),
together with non-vacuity and sharpness witnesses under standard Lean axioms.
-/

public section

open Filter Set MvPolynomial Real.OMinimalStructure VariationalAnalysis
open scoped Topology NNReal

namespace Real.OMinimalStructure

/-- General definable fiber infimum in `D`: if `U ⊆ Fin p → ℝ` and `A ⊆ Fin (p + m) → ℝ` are
`D`-definable, `obj` is `D`-definable on `A`, and every fiber over `x ∈ U` is nonempty and bounded
below, then `x ↦ sInf {r | ∃ y, Fin.append x y ∈ A ∧ r = obj (Fin.append x y)}` is
`D`-definable on `U`. -/
theorem isDefinableFun_parametric_sInf {D : Real.OMinimalStructure} {p m : ℕ}
    {U : Set (Fin p → ℝ)} {A : Set (Fin (p + m) → ℝ)} {obj : (Fin (p + m) → ℝ) → ℝ}
    (hU : D.IsDefinable U) (hobj : D.IsDefinableFun A obj)
    (hne : ∀ x ∈ U, ∃ y : Fin m → ℝ, Fin.append x y ∈ A)
    (hbdd : ∀ x ∈ U, BddBelow
      {r : ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A ∧ r = obj (Fin.append x y)}) :
    D.IsDefinableFun U (fun x ↦ sInf {r : ℝ | ∃ y : Fin m → ℝ,
      Fin.append x y ∈ A ∧ r = obj (Fin.append x y)}) := by
  let G : Set (Fin ((p + m) + 1) → ℝ) :=
    {z | Fin.init z ∈ A ∧ z (Fin.last (p + m)) = obj (Fin.init z)}
  have hG : D.IsDefinable G := isDefinableFun_iff.1 hobj
  let N₁ : ℕ := p + 1
  let σ₁ : Fin ((p + m) + 1) → Fin (N₁ + (m + 1)) :=
    Fin.lastCases (Fin.natAdd N₁ (Fin.last m))
      (Fin.addCases (fun i ↦ Fin.castAdd (m + 1) i.castSucc)
        (fun j ↦ Fin.natAdd N₁ j.castSucc))
  have hle_set : D.IsDefinable {w : Fin (N₁ + (m + 1)) → ℝ |
      w (Fin.castAdd (m + 1) (Fin.last p)) ≤ w (Fin.natAdd N₁ (Fin.last m))} :=
    IsDefinable.le_coord D (Fin.castAdd (m + 1) (Fin.last p)) (Fin.natAdd N₁ (Fin.last m))
  have hlb : D.IsDefinable {u : Fin (p + 1) → ℝ | ∀ ys : Fin (m + 1) → ℝ,
      Fin.append (Fin.init u) (Fin.init ys) ∈ A →
      ys (Fin.last m) = obj (Fin.append (Fin.init u) (Fin.init ys)) →
      u (Fin.last p) ≤ ys (Fin.last m)} := by
    refine (((hG.preimage_coord σ₁).compl).union hle_set).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    refine forall_congr' fun ys ↦ ?_
    have hinit : Fin.init (Fin.append u ys ∘ σ₁) = Fin.append (Fin.init u) (Fin.init ys) := by
      ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · change Fin.append u ys (σ₁ (Fin.castAdd m i).castSucc) = _
        dsimp only [σ₁]
        rw [Fin.lastCases_castSucc, Fin.addCases_left, Fin.append_left, Fin.append_left]; rfl
      · change Fin.append u ys (σ₁ (Fin.natAdd p j).castSucc) = _
        dsimp only [σ₁]
        rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.append_right, Fin.append_right]; rfl
    have hlast : (Fin.append u ys ∘ σ₁) (Fin.last (p + m)) = ys (Fin.last m) := by
      change Fin.append u ys (σ₁ (Fin.last (p + m))) = _
      dsimp only [σ₁]; rw [Fin.lastCases_last, Fin.append_right]
    have hur : Fin.append u ys (Fin.castAdd (m + 1) (Fin.last p)) = u (Fin.last p) :=
      Fin.append_left u ys (Fin.last p)
    have hus : Fin.append u ys (Fin.natAdd N₁ (Fin.last m)) = ys (Fin.last m) :=
      Fin.append_right u ys (Fin.last m)
    change (¬ (Fin.init (Fin.append u ys ∘ σ₁) ∈ A ∧
        (Fin.append u ys ∘ σ₁) (Fin.last (p + m)) = obj (Fin.init (Fin.append u ys ∘ σ₁))) ∨
        Fin.append u ys (Fin.castAdd (m + 1) (Fin.last p)) ≤
        Fin.append u ys (Fin.natAdd N₁ (Fin.last m))) ↔ _
    rw [hinit, hlast, hur, hus]
    tauto
  let N₂ : ℕ := (p + 1) + 1
  let σ₂ : Fin ((p + m) + 1) → Fin (N₂ + (m + 1)) :=
    Fin.lastCases (Fin.natAdd N₂ (Fin.last m))
      (Fin.addCases (fun i ↦ Fin.castAdd (m + 1) i.castSucc.castSucc)
        (fun j ↦ Fin.natAdd N₂ j.castSucc))
  let Plt : MvPolynomial (Fin (N₂ + (m + 1))) ℝ :=
    X (Fin.castAdd (m + 1) (Fin.last p).castSucc) + X (Fin.castAdd (m + 1) (Fin.last (p + 1))) -
      X (Fin.natAdd N₂ (Fin.last m))
  have hlt_set : D.IsDefinable {w : Fin (N₂ + (m + 1)) → ℝ |
      w (Fin.natAdd N₂ (Fin.last m)) <
        w (Fin.castAdd (m + 1) (Fin.last p).castSucc) +
        w (Fin.castAdd (m + 1) (Fin.last (p + 1)))} :=
    (IsDefinable.poly_le D Plt 0).compl.of_eq (Set.ext fun w ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, Plt, map_sub, map_add, map_zero, eval_X, not_le,
        sub_pos])
  have hex_ys := ((hG.preimage_coord σ₂).inter hlt_set).exists_append
  have hub : D.IsDefinable {u : Fin (p + 1) → ℝ | ∀ ε > (0 : ℝ), ∃ ys : Fin (m + 1) → ℝ,
      Fin.append (Fin.init u) (Fin.init ys) ∈ A ∧
      ys (Fin.last m) = obj (Fin.append (Fin.init u) (Fin.init ys)) ∧
      ys (Fin.last m) < u (Fin.last p) + ε} := by
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last (p + 1))).compl.union
      hex_ys).forall_snoc.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Fin.snoc_last]
    refine forall_congr' fun ε ↦ ?_
    have hiff : (∃ ys : Fin (m + 1) → ℝ, Fin.append (Fin.snoc u ε) ys ∘ σ₂ ∈ G ∧
        Fin.append (Fin.snoc u ε) ys (Fin.natAdd N₂ (Fin.last m)) <
          Fin.append (Fin.snoc u ε) ys (Fin.castAdd (m + 1) (Fin.last p).castSucc) +
          Fin.append (Fin.snoc u ε) ys (Fin.castAdd (m + 1) (Fin.last (p + 1)))) ↔
      ∃ ys : Fin (m + 1) → ℝ, Fin.append (Fin.init u) (Fin.init ys) ∈ A ∧
        ys (Fin.last m) = obj (Fin.append (Fin.init u) (Fin.init ys)) ∧
        ys (Fin.last m) < u (Fin.last p) + ε := by
      refine exists_congr fun ys ↦ ?_
      have hinit : Fin.init (Fin.append (Fin.snoc u ε) ys ∘ σ₂) =
          Fin.append (Fin.init u) (Fin.init ys) := by
        ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · change Fin.append (Fin.snoc u ε) ys (σ₂ (Fin.castAdd m i).castSucc) = _
          dsimp only [σ₂]
          rw [Fin.lastCases_castSucc, Fin.addCases_left, Fin.append_left, Fin.snoc_castSucc,
            Fin.append_left]; rfl
        · change Fin.append (Fin.snoc u ε) ys (σ₂ (Fin.natAdd p j).castSucc) = _
          dsimp only [σ₂]
          rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.append_right, Fin.append_right]; rfl
      have hlast : (Fin.append (Fin.snoc u ε) ys ∘ σ₂) (Fin.last (p + m)) = ys (Fin.last m) := by
        change Fin.append (Fin.snoc u ε) ys (σ₂ (Fin.last (p + m))) = _
        dsimp only [σ₂]; rw [Fin.lastCases_last, Fin.append_right]
      have hur : Fin.append (Fin.snoc u ε) ys (Fin.castAdd (m + 1) (Fin.last p).castSucc) =
          u (Fin.last p) := by
        rw [Fin.append_left, Fin.snoc_castSucc]
      have huε : Fin.append (Fin.snoc u ε) ys (Fin.castAdd (m + 1) (Fin.last (p + 1))) = ε := by
        rw [Fin.append_left, Fin.snoc_last]
      have hus : Fin.append (Fin.snoc u ε) ys (Fin.natAdd N₂ (Fin.last m)) = ys (Fin.last m) :=
        Fin.append_right (Fin.snoc u ε) ys (Fin.last m)
      change (Fin.init (Fin.append (Fin.snoc u ε) ys ∘ σ₂) ∈ A ∧
        (Fin.append (Fin.snoc u ε) ys ∘ σ₂) (Fin.last (p + m)) =
          obj (Fin.init (Fin.append (Fin.snoc u ε) ys ∘ σ₂))) ∧
        Fin.append (Fin.snoc u ε) ys (Fin.natAdd N₂ (Fin.last m)) <
          Fin.append (Fin.snoc u ε) ys (Fin.castAdd (m + 1) (Fin.last p).castSucc) +
          Fin.append (Fin.snoc u ε) ys (Fin.castAdd (m + 1) (Fin.last (p + 1))) ↔ _
      rw [hinit, hlast, hur, huε, hus, and_assoc]
    exact (or_congr_right hiff).trans imp_iff_not_or.symm
  refine ((hU.preimage_coord Fin.castSucc).inter (hlb.inter hub)).of_eq (Set.ext fun u ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff]
  change (Fin.init u ∈ U ∧ _ ∧ _) ↔ (Fin.init u ∈ U ∧ u (Fin.last p) = _)
  refine and_congr_right fun huU ↦ ?_
  set S_u : Set ℝ :=
    {r : ℝ | ∃ y : Fin m → ℝ, Fin.append (Fin.init u) y ∈ A ∧ r = obj (Fin.append (Fin.init u) y)}
  have hS_ne : S_u.Nonempty := by
    obtain ⟨y, hy⟩ := hne (Fin.init u) huU
    exact ⟨obj (Fin.append (Fin.init u) y), y, hy, rfl⟩
  have hS_bdd : BddBelow S_u := hbdd (Fin.init u) huU
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (le_csInf hS_ne ?_) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · rintro r ⟨y, hy, rfl⟩
      simpa [Fin.snoc_last] using h1 (Fin.snoc y (obj (Fin.append (Fin.init u) y)))
        (by simpa [Fin.init_snoc] using hy) (by simp [Fin.init_snoc, Fin.snoc_last])
    · obtain ⟨ys, hyA, hyeq, hylt⟩ := h2 ε hε
      rw [hyeq] at hylt
      exact (csInf_le hS_bdd ⟨Fin.init ys, hyA, rfl⟩).trans hylt.le
  · intro heq
    rw [heq]
    refine ⟨fun ys hyA hyeq ↦ ?_, fun ε hε ↦ ?_⟩
    · rw [hyeq]
      exact csInf_le hS_bdd ⟨Fin.init ys, hyA, rfl⟩
    · obtain ⟨_, ⟨y, hyA, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right _ hε)
      exact ⟨Fin.snoc y (obj (Fin.append (Fin.init u) y)),
        by simpa [Fin.init_snoc] using hyA, by simp [Fin.init_snoc], by simpa using hlt⟩

end Real.OMinimalStructure

namespace VariationalAnalysis

section LocalCongruence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma frechetSubdiff_congr_nhds {φ₁ φ₂ : E → EReal} {x : E} (h : φ₁ =ᶠ[𝓝 x] φ₂) :
    frechetSubdiff φ₁ x = frechetSubdiff φ₂ x := by
  ext ξ
  have hx : φ₁ x = φ₂ x := h.eq_of_nhds
  simp only [mem_frechetSubdiff_iff, hx]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  exact Filter.eventually_congr (h.mono fun y hy ↦ by rw [hy])

private lemma limitingSubdiff_congr_nhds {φ₁ φ₂ : E → EReal} {x : E} (h : φ₁ =ᶠ[𝓝 x] φ₂) :
    limitingSubdiff φ₁ x = limitingSubdiff φ₂ x := by
  suffices hsub : ∀ {ψ₁ ψ₂ : E → EReal}, ψ₁ =ᶠ[𝓝 x] ψ₂ →
      limitingSubdiff ψ₁ x ⊆ limitingSubdiff ψ₂ x from
    Subset.antisymm (hsub h) (hsub h.symm)
  intro ψ₁ ψ₂ h₁₂ ξ ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have h12x : ψ₁ x = ψ₂ x := h₁₂.eq_of_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (h₁₂.and h₁₂.eventuallyEq_nhds))
  refine ⟨h12x ▸ hbot, h12x ▸ htop, fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
    hu.comp (tendsto_add_atTop_nat N), ?_, hη.comp (tendsto_add_atTop_nat N)⟩
  · have hstep := hN (n + N) (Nat.le_add_left N n)
    rw [← frechetSubdiff_congr_nhds hstep.2]
    exact hmem (n + N)
  · rw [← h12x]
    refine (hval.comp (tendsto_add_atTop_nat N)).congr fun n ↦ ?_
    exact congrArg EReal.toReal (hN (n + N) (Nat.le_add_left N n)).1

/-- `HasLocalSubdiffKLAt` is invariant under local equality `φ₁ =ᶠ[𝓝 x₀] φ₂`. -/
theorem hasLocalSubdiffKLAt_congr_nhds {φ₁ φ₂ : E → EReal} {x₀ : E} (h : φ₁ =ᶠ[𝓝 x₀] φ₂) :
    HasLocalSubdiffKLAt φ₁ x₀ ↔ HasLocalSubdiffKLAt φ₂ x₀ := by
  suffices himp : ∀ {ψ₁ ψ₂ : E → EReal}, ψ₁ =ᶠ[𝓝 x₀] ψ₂ →
      HasLocalSubdiffKLAt ψ₁ x₀ → HasLocalSubdiffKLAt ψ₂ x₀ from
    ⟨himp h, himp h.symm⟩
  intro ψ₁ ψ₂ h₁₂ ⟨hbot, htop, U, hU, η, χ, hdes, hkl⟩
  have hx : ψ₁ x₀ = ψ₂ x₀ := h₁₂.eq_of_nhds
  refine ⟨hx ▸ hbot, hx ▸ htop, U ∩ {y | ψ₁ =ᶠ[𝓝 y] ψ₂},
    Filter.inter_mem hU h₁₂.eventuallyEq_nhds, η, χ, hdes,
    fun y hy hbot₂ htop₂ hval ξ hξ ↦ ?_⟩
  have hy_eq_nhds : ψ₁ =ᶠ[𝓝 y] ψ₂ := hy.2
  have hy_eq : ψ₁ y = ψ₂ y := hy_eq_nhds.eq_of_nhds
  rw [← limitingSubdiff_congr_nhds hy_eq_nhds] at hξ
  rw [← hx, ← hy_eq] at hval ⊢
  exact hkl y hy.1 (hy_eq ▸ hbot₂) (hy_eq ▸ htop₂) hval ξ hξ

/-- `HasSubdiffLojasiewiczAt` is invariant under local equality `φ₁ =ᶠ[𝓝 x₀] φ₂`. -/
theorem hasSubdiffLojasiewiczAt_congr_nhds {φ₁ φ₂ : E → EReal} {x₀ : E} {θ : ℝ}
    (h : φ₁ =ᶠ[𝓝 x₀] φ₂) :
    HasSubdiffLojasiewiczAt φ₁ x₀ θ ↔ HasSubdiffLojasiewiczAt φ₂ x₀ θ := by
  suffices himp : ∀ {ψ₁ ψ₂ : E → EReal}, ψ₁ =ᶠ[𝓝 x₀] ψ₂ →
      HasSubdiffLojasiewiczAt ψ₁ x₀ θ → HasSubdiffLojasiewiczAt ψ₂ x₀ θ from
    ⟨himp h, himp h.symm⟩
  intro ψ₁ ψ₂ h₁₂ ⟨hθ, hbot, htop, U, hU, η, c, hc, hdes, hkl⟩
  have hx : ψ₁ x₀ = ψ₂ x₀ := h₁₂.eq_of_nhds
  refine ⟨hθ, hx ▸ hbot, hx ▸ htop, U ∩ {y | ψ₁ =ᶠ[𝓝 y] ψ₂},
    Filter.inter_mem hU h₁₂.eventuallyEq_nhds, η, c, hc, hdes,
    fun y hy hbot₂ htop₂ hval ξ hξ ↦ ?_⟩
  have hy_eq_nhds : ψ₁ =ᶠ[𝓝 y] ψ₂ := hy.2
  have hy_eq : ψ₁ y = ψ₂ y := hy_eq_nhds.eq_of_nhds
  rw [← limitingSubdiff_congr_nhds hy_eq_nhds] at hξ
  rw [← hx, ← hy_eq] at hval ⊢
  exact hkl y hy.1 (hy_eq ▸ hbot₂) (hy_eq ▸ htop₂) hval ξ hξ

end LocalCongruence

namespace OMinimalDefinable

/-- Extending a definable fiber infimum on `U` by `⊤` outside `U` yields `IsDefinableEReal D`. -/
theorem isDefinableEReal_iInf {D : Real.OMinimalStructure} {p m : ℕ}
    {U : Set (Fin p → ℝ)} {A : Set (Fin (p + m) → ℝ)} {obj : (Fin (p + m) → ℝ) → ℝ}
    [DecidablePred (· ∈ U)]
    (hU : D.IsDefinable U) (hobj : D.IsDefinableFun A obj)
    (hne : ∀ x ∈ U, ∃ y : Fin m → ℝ, Fin.append x y ∈ A)
    (hbdd : ∀ x ∈ U, BddBelow
      {r : ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A ∧ r = obj (Fin.append x y)}) :
    IsDefinableEReal D (fun x ↦ if x ∈ U then
      ((sInf {r : ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A ∧ r = obj (Fin.append x y)} : ℝ) :
        EReal)
      else ⊤) :=
  isDefinableEReal_coeOn (D.isDefinableFun_parametric_sInf hU hobj hne hbdd)

/-- Every `IsDefinableEReal D` functional taking only finite values (`∀ x, φ x ≠ ⊤`) defines a
globally `D`-definable scalar function `x ↦ (φ x).toReal`. -/
theorem isDefinableFun_toReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (htop : ∀ x, φ x ≠ ⊤) :
    D.IsDefinableFun Set.univ (fun x ↦ (φ x).toReal) := by
  refine hφ.definable_graph.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_univ, true_and]
  have hcoe := EReal.coe_toReal (htop (Fin.init z)) (hφ.ne_bot (Fin.init z))
  exact ⟨fun h ↦ by rw [← hcoe, EReal.coe_eq_coe_iff] at h; exact h.symm, fun h ↦ by rw [h, hcoe]⟩

/-- **Fenchel-conjugate closure**: if `φ : (Fin n → ℝ) → EReal` is proper (`∃ x₀, φ x₀ ≠ ⊤`) and
`IsDefinableEReal D φ`, then its coordinate Legendre–Fenchel conjugate
`y ↦ ⨆ x, ((∑ i, x i * y i : ℝ) : EReal) - φ x` is `IsDefinableEReal D`. -/
theorem isDefinableEReal_fenchelConjugate {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (hne : ∃ x₀ : Fin n → ℝ, φ x₀ ≠ ⊤) :
    IsDefinableEReal D
      (fun y : Fin n → ℝ ↦ ⨆ x : Fin n → ℝ, ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x) := by
  have hne_bot (y : Fin n → ℝ) :
      (⨆ x : Fin n → ℝ, ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x) ≠ ⊥ := fun hbot ↦ by
    obtain ⟨x₀, hx₀⟩ := hne
    have hle : ((∑ i : Fin n, x₀ i * y i : ℝ) : EReal) - φ x₀ ≤
        ⨆ x : Fin n → ℝ, ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x :=
      le_iSup (fun x ↦ ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x) x₀
    rw [hbot, le_bot_iff, ← EReal.coe_toReal hx₀ (hφ.ne_bot x₀), ← EReal.coe_sub] at hle
    exact EReal.coe_ne_bot _ hle
  refine ⟨hne_bot, ?_⟩
  let σ₁ : Fin (n + 1) → Fin ((n + 1) + (n + 1)) :=
    Fin.lastCases (Fin.natAdd (n + 1) (Fin.last n))
      (fun i ↦ Fin.natAdd (n + 1) i.castSucc)
  let Pdiff₁ : MvPolynomial (Fin ((n + 1) + (n + 1))) ℝ :=
    (∑ i : Fin n, X (Fin.natAdd (n + 1) i.castSucc) * X (Fin.castAdd (n + 1) i.castSucc)) -
      X (Fin.natAdd (n + 1) (Fin.last n))
  let Pt₁ : MvPolynomial (Fin ((n + 1) + (n + 1))) ℝ :=
    X (Fin.castAdd (n + 1) (Fin.last n))
  have hlb : D.IsDefinable {u : Fin (n + 1) → ℝ | ∀ xs : Fin (n + 1) → ℝ,
      φ (Fin.init xs) = (xs (Fin.last n) : EReal) →
      (∑ i : Fin n, Fin.init xs i * Fin.init u i) - xs (Fin.last n) ≤ u (Fin.last n)} := by
    refine (((hφ.definable_graph.preimage_coord σ₁).compl).union
      (IsDefinable.poly_le D Pdiff₁ Pt₁)).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Pdiff₁, Pt₁, map_sub, map_sum, map_mul,
      eval_X, Fin.append_left, Fin.append_right]
    refine forall_congr' fun xs ↦ ?_
    have hxs : Fin.append u xs ∘ σ₁ = xs := funext fun k ↦
      Fin.lastCases
        (by change Fin.append u xs (σ₁ (Fin.last n)) = _
            dsimp only [σ₁]; rw [Fin.lastCases_last, Fin.append_right])
        (fun i ↦ by
            change Fin.append u xs (σ₁ i.castSucc) = _
            dsimp only [σ₁]; rw [Fin.lastCases_castSucc, Fin.append_right]) k
    change (¬ Fin.append u xs ∘ σ₁ ∈ {z | φ (Fin.init z) = (z (Fin.last n) : EReal)} ∨
      (∑ i : Fin n, xs i.castSucc * u i.castSucc) - xs (Fin.last n) ≤ u (Fin.last n)) ↔ _
    rw [hxs]
    exact imp_iff_not_or.symm
  let N₂ : ℕ := (n + 1) + 1
  let σ₂ : Fin (n + 1) → Fin (N₂ + (n + 1)) :=
    Fin.lastCases (Fin.natAdd N₂ (Fin.last n))
      (fun i ↦ Fin.natAdd N₂ i.castSucc)
  let Pdiff₂ : MvPolynomial (Fin (N₂ + (n + 1))) ℝ :=
    (∑ i : Fin n, X (Fin.natAdd N₂ i.castSucc) *
      X (Fin.castAdd (n + 1) i.castSucc.castSucc)) - X (Fin.natAdd N₂ (Fin.last n))
  let Plhs₂ : MvPolynomial (Fin (N₂ + (n + 1))) ℝ :=
    X (Fin.castAdd (n + 1) (Fin.last n).castSucc) -
      X (Fin.castAdd (n + 1) (Fin.last (n + 1)))
  have hlt_set : D.IsDefinable {w : Fin (N₂ + (n + 1)) → ℝ |
      MvPolynomial.eval w Plhs₂ < MvPolynomial.eval w Pdiff₂} :=
    (IsDefinable.poly_le D Pdiff₂ Plhs₂).compl.of_eq (by ext w; simp)
  have hex_xs := ((hφ.definable_graph.preimage_coord σ₂).inter hlt_set).exists_append
  have hub : D.IsDefinable {u : Fin (n + 1) → ℝ | ∀ ε > (0 : ℝ), ∃ xs : Fin (n + 1) → ℝ,
      φ (Fin.init xs) = (xs (Fin.last n) : EReal) ∧
      u (Fin.last n) - ε < (∑ i : Fin n, Fin.init xs i * Fin.init u i) - xs (Fin.last n)} := by
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last (n + 1))).compl.union
      hex_xs).forall_snoc.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Fin.snoc_last]
    refine forall_congr' fun ε ↦ ?_
    have hxs (xs : Fin (n + 1) → ℝ) : Fin.append (Fin.snoc u ε) xs ∘ σ₂ = xs := funext fun k ↦
      Fin.lastCases
        (by change Fin.append (Fin.snoc u ε) xs (σ₂ (Fin.last n)) = _
            dsimp only [σ₂]; rw [Fin.lastCases_last, Fin.append_right (Fin.snoc u ε) xs])
        (fun i ↦ by
          change Fin.append (Fin.snoc u ε) xs (σ₂ i.castSucc) = _
          dsimp only [σ₂]; rw [Fin.lastCases_castSucc, Fin.append_right (Fin.snoc u ε) xs]) k
    have hiff : (∃ xs : Fin (n + 1) → ℝ,
          φ (Fin.init (Fin.append (Fin.snoc u ε) xs ∘ σ₂)) =
            ((Fin.append (Fin.snoc u ε) xs ∘ σ₂) (Fin.last n) : EReal) ∧
          MvPolynomial.eval (Fin.append (Fin.snoc u ε) xs) Plhs₂ <
            MvPolynomial.eval (Fin.append (Fin.snoc u ε) xs) Pdiff₂) ↔
        ∃ xs : Fin (n + 1) → ℝ, φ (Fin.init xs) = (xs (Fin.last n) : EReal) ∧
          u (Fin.last n) - ε < (∑ i : Fin n, Fin.init xs i * Fin.init u i) - xs (Fin.last n) := by
      refine exists_congr fun xs ↦ ?_
      have hplhs : MvPolynomial.eval (Fin.append (Fin.snoc u ε) xs) Plhs₂ =
          u (Fin.last n) - ε := by
        simp only [Plhs₂, map_sub, eval_X, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_last]
      have hpdiff : MvPolynomial.eval (Fin.append (Fin.snoc u ε) xs) Pdiff₂ =
          (∑ i : Fin n, Fin.init xs i * Fin.init u i) - xs (Fin.last n) := by
        simp only [Pdiff₂, map_sub, map_sum, map_mul, eval_X, Fin.append_left, Fin.snoc_castSucc]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Fin.append_right (Fin.snoc u ε) xs]; rfl
        · exact Fin.append_right (Fin.snoc u ε) xs (Fin.last n)
      rw [hxs xs, hplhs, hpdiff]
    exact (or_congr_right hiff).trans imp_iff_not_or.symm
  refine (hlb.inter hub).of_eq (Set.ext fun u ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff]
  set y : Fin n → ℝ := Fin.init u
  set t : ℝ := u (Fin.last n)
  constructor
  · rintro ⟨h1, h2⟩
    have hsup_le : (⨆ x : Fin n → ℝ, ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x) ≤
        (t : EReal) := by
      refine iSup_le fun x ↦ ?_
      generalize hφx : φ x = zx
      induction zx with
      | bot => exact False.elim (hφ.ne_bot x hφx)
      | top => simp
      | coe r =>
        have hxr := h1 (Fin.snoc x r) (by simpa [Fin.init_snoc] using hφx)
        rw [Fin.init_snoc, Fin.snoc_last] at hxr
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact hxr
    have hne_top : (⨆ x : Fin n → ℝ, ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x) ≠ ⊤ :=
      fun htop ↦ EReal.coe_ne_top t (top_le_iff.1 (htop ▸ hsup_le))
    conv_lhs => rw [← EReal.coe_toReal hne_top (hne_bot y)]
    rw [EReal.coe_eq_coe_iff]
    refine le_antisymm (EReal.coe_le_coe_iff.1 <| by
      simpa [EReal.coe_toReal hne_top (hne_bot y)] using hsup_le) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨xs, hxs, hlt⟩ := h2 ε hε
    have hle : ((∑ i : Fin n, Fin.init xs i * y i - xs (Fin.last n) : ℝ) : EReal) ≤
        ((⨆ x : Fin n → ℝ, ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x).toReal : EReal) := by
      rw [EReal.coe_toReal hne_top (hne_bot y), EReal.coe_sub, ← hxs]
      exact le_iSup (fun x ↦ ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x) (Fin.init xs)
    rw [EReal.coe_le_coe_iff] at hle
    linarith
  · intro heq
    refine ⟨fun xs hxs ↦ ?_, fun ε hε ↦ ?_⟩
    · exact EReal.coe_le_coe_iff.1 <| by
        rw [← heq, EReal.coe_sub, ← hxs]
        exact le_iSup (fun x ↦ ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x) (Fin.init xs)
    · have hlt : ((t - ε : ℝ) : EReal) <
          ⨆ x : Fin n → ℝ, ((∑ i : Fin n, x i * y i : ℝ) : EReal) - φ x := by
        rw [heq, EReal.coe_lt_coe_iff]; linarith
      obtain ⟨x, hx⟩ := lt_iSup_iff.1 hlt
      generalize hφx : φ x = zx at hx
      induction zx with
      | bot => exact False.elim (hφ.ne_bot x hφx)
      | top => simp at hx
      | coe r =>
        rw [← EReal.coe_sub, EReal.coe_lt_coe_iff] at hx
        exact ⟨Fin.snoc x r, by simpa [Fin.init_snoc] using hφx,
          by simpa [Fin.init_snoc] using hx⟩

/-- Every `IsDefinableEReal D` functional on `Fin n → ℝ` (for polynomially bounded `D`) satisfies
`HasSubdiffLojasiewiczAt φ x₀ θ` for some exponent `θ ∈ Set.Ico (1 / 2) 1` at every point `x₀`
with `φ x₀ ≠ ⊤`. -/
theorem hasSubdiffLojasiewiczAt_of_isDefinableEReal
    {D : Real.OMinimalStructure} (hpoly : D.IsPolynomiallyBounded)
    {n : ℕ} {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) {x₀ : Fin n → ℝ}
    (htop : φ x₀ ≠ ⊤) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, HasSubdiffLojasiewiczAt φ x₀ θ := by
  obtain ⟨U, hU, η, c, θ, hc, hθ, hdes, hkl⟩ :=
    exists_lojasiewiczProfile_subdiffKL_of_isDefinableEReal hpoly hφ x₀
  let θ' : ℝ := max θ (1 / 2)
  have hθ' : θ' ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_max_right _ _, max_lt hθ.2 (by norm_num)⟩
  have hθ'_Ioo : θ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ'.1], hθ'.2⟩
  refine ⟨θ', hθ', hθ'_Ioo, hφ.ne_bot x₀, htop, U, hU, min η 1, c, hc,
    TauCeti.isDesingularizingOn_lojasiewiczProfile (lt_min hdes.eta_pos zero_lt_one) hc
      ⟨hθ'_Ioo.1.le, hθ'_Ioo.2⟩,
    fun y hy hboty htopy hval ξ hξ ↦ ?_⟩
  set t : ℝ := (φ y).toReal - (φ x₀).toReal
  have ht_pos : 0 < t := sub_pos.2 hval.1
  have ht_le1 : t ≤ 1 := by linarith [hval.2, min_le_right η 1]
  have h1 := hkl y hy hboty htopy ⟨hval.1, by linarith [hval.2, min_le_left η 1]⟩ ξ hξ
  rw [TauCeti.deriv_lojasiewiczProfile hθ.2 ht_pos] at h1
  rw [TauCeti.deriv_lojasiewiczProfile hθ'.2 ht_pos]
  have hrpow : t ^ (-θ) ≤ t ^ (-θ') :=
    Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (neg_le_neg (le_max_left θ (1 / 2)))
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow hc.le) (norm_nonneg ξ))

/-- Coordinate-free finite-dimensional Łojasiewicz exponent theorem: if `φ : E → EReal` on a real
normed space `E` pulls back along a continuous linear equivalence `e : (Fin n → ℝ) ≃L[ℝ] E` to an
`IsDefinableEReal D` functional for polynomially bounded `D`, then at every `x₀ : E` with
`φ x₀ ≠ ⊤`, `HasSubdiffLojasiewiczAt φ x₀ θ` holds for some `θ ∈ Set.Ico (1 / 2) 1`. -/
theorem hasSubdiffLojasiewiczAt_of_isDefinableEReal_comp
    {D : Real.OMinimalStructure} (hpoly : D.IsPolynomiallyBounded)
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} (e : (Fin n → ℝ) ≃L[ℝ] E) (hφ : IsDefinableEReal D (φ ∘ e))
    {x₀ : E} (htop : φ x₀ ≠ ⊤) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, HasSubdiffLojasiewiczAt φ x₀ θ := by
  obtain ⟨θ, hθ, hkl⟩ := hasSubdiffLojasiewiczAt_of_isDefinableEReal hpoly hφ
    (x₀ := e.symm x₀) (by simpa using htop)
  rw [hasSubdiffLojasiewiczAt_comp_continuousLinearEquiv e, e.apply_symm_apply] at hkl
  exact ⟨θ, hθ, hkl⟩

section Witnesses

/-- `[Nontrivial]` positive witness: for every polynomially bounded `D`, the Legendre–Fenchel
conjugate of the compact-interval indicator `charIndicator {x : Fin 1 → ℝ | |x 0| ≤ 1}` equals
`y ↦ (|y 0| : EReal)`, is `IsDefinableEReal D`, and satisfies `HasSubdiffLojasiewiczAt` at `0` for
some `θ ∈ [1 / 2, 1)`. -/
theorem exists_nontrivial_isDefinableEReal_fenchelConjugate
    {D : Real.OMinimalStructure} (hpoly : D.IsPolynomiallyBounded) :
    let S : Set (Fin 1 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
    let φstar : (Fin 1 → ℝ) → EReal :=
      fun y ↦ ⨆ x : Fin 1 → ℝ, ((∑ i : Fin 1, x i * y i : ℝ) : EReal) - charIndicator S x
    (∀ y : Fin 1 → ℝ, φstar y = ((|y 0| : ℝ) : EReal)) ∧
      IsDefinableEReal D φstar ∧
      (∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, HasSubdiffLojasiewiczAt φstar 0 θ) := by
  intro S φstar
  have hS_def : D.IsDefinable S :=
    (IsDefinable.const_le_coord D (-1) 0).inter (IsDefinable.coord_le_const D 0 1)
  have h0S : (0 : Fin 1 → ℝ) ∈ S := ⟨by simp, by simp⟩
  have hφ_def : IsDefinableEReal D φstar :=
    isDefinableEReal_fenchelConjugate (isDefinableEReal_charIndicator hS_def)
      ⟨0, by rw [charIndicator_of_mem h0S]; exact EReal.coe_ne_top 0⟩
  have hval : ∀ y : Fin 1 → ℝ, φstar y = ((|y 0| : ℝ) : EReal) := fun y ↦ by
    refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · by_cases hx : x ∈ S
      · rw [charIndicator_of_mem hx, ← EReal.coe_zero, ← EReal.coe_sub, sub_zero, Fin.sum_univ_one,
          EReal.coe_le_coe_iff]
        exact (le_abs_self _).trans <| by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hx)
      · rw [charIndicator_of_notMem hx, EReal.sub_top]; exact bot_le
    · let x_opt : Fin 1 → ℝ := fun _ ↦ if 0 ≤ y 0 then 1 else -1
      have hx_mem : x_opt ∈ S := by dsimp [S, x_opt]; split_ifs <;> constructor <;> norm_num
      refine le_trans ?_ (le_iSup (fun x ↦ ((∑ i : Fin 1, x i * y i : ℝ) : EReal) -
        charIndicator S x) x_opt)
      rw [charIndicator_of_mem hx_mem, ← EReal.coe_zero, ← EReal.coe_sub, sub_zero,
        Fin.sum_univ_one, EReal.coe_le_coe_iff]
      dsimp [x_opt]; split_ifs with hy
      · rw [one_mul, abs_of_nonneg hy]
      · rw [neg_one_mul, abs_of_neg (not_le.1 hy)]
  exact ⟨hval, hφ_def, hasSubdiffLojasiewiczAt_of_isDefinableEReal hpoly hφ_def
    (by rw [hval 0]; exact EReal.coe_ne_top _)⟩

/-- `[Nontrivial]` sharpness witness for `BddBelow` in `isDefinableFun_parametric_sInf`: when the
linear objective `y ↦ y 0` is unbounded below on every fiber over `U = univ`, the real `sInf`
collapses to the junk value `sInf univ = 0` rather than a genuine lower bound. -/
theorem exists_unbounded_sInf_not_isGLB (D : Real.OMinimalStructure) :
    let U : Set (Fin 1 → ℝ) := Set.univ
    let A : Set (Fin (1 + 1) → ℝ) := Set.univ
    let obj : (Fin (1 + 1) → ℝ) → ℝ := fun z ↦ z 1
    D.IsDefinable U ∧ D.IsDefinableFun A obj ∧
      (∀ x ∈ U, ∃ y : Fin 1 → ℝ, Fin.append x y ∈ A) ∧
      (∀ x ∈ U,
        ¬ BddBelow {r : ℝ | ∃ y : Fin 1 → ℝ, Fin.append x y ∈ A ∧ r = obj (Fin.append x y)}) ∧
      ¬ IsGLB {r : ℝ | ∃ y : Fin 1 → ℝ, Fin.append (0 : Fin 1 → ℝ) y ∈ A ∧
            r = obj (Fin.append 0 y)}
          (sInf {r : ℝ | ∃ y : Fin 1 → ℝ, Fin.append (0 : Fin 1 → ℝ) y ∈ A ∧
            r = obj (Fin.append 0 y)}) := by
  intro U A obj
  have hfib_eq : ∀ x : Fin 1 → ℝ,
      {r : ℝ | ∃ y : Fin 1 → ℝ, Fin.append x y ∈ A ∧ r = obj (Fin.append x y)} = Set.univ :=
    fun x ↦ Set.eq_univ_iff_forall.2 fun r ↦ ⟨fun _ ↦ r, trivial, by
      change r = Fin.append x (fun _ ↦ r) (Fin.natAdd 1 (0 : Fin 1))
      rw [Fin.append_right]⟩
  have hnot_bdd : ¬ BddBelow (Set.univ : Set ℝ) := fun ⟨b, hb⟩ ↦
    not_lt_of_ge (hb (Set.mem_univ (b - 1))) (sub_one_lt b)
  refine ⟨IsDefinable.univ D 1, IsDefinableFun.proj (IsDefinable.univ D 2) 1,
    fun _ _ ↦ ⟨0, trivial⟩, fun x _ ↦ hfib_eq x ▸ hnot_bdd, ?_⟩
  rw [hfib_eq 0]; exact fun hglb ↦ hnot_bdd hglb.bddBelow

end Witnesses

end OMinimalDefinable

end VariationalAnalysis
