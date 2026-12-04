module

public import PaperLib.Order.Domain.Kegelspitze
public import PaperLib.Order.Domain.SubprobValuation
public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.Order.DirSupClosed

/-!
# The Subprobability Valuation Monad on Dcpos

Develops separate-to-joint Scott-continuity and the sub-dcpo (`DirSupClosed`) API, finite
averaging linearity and change of variables for Choquet integration, and the Kleisli extension,
functoriality, and monad structure of the continuous subprobability valuation monad
`DcpoSubprobValuation` on `Order.DcpoCat`. All proofs use standard Lean axioms only.

## Main declarations

- `Order.scottContinuous_prod_iff`, `Order.dirSupClosed_preimage`, `Order.dirSupClosed_eqLocus`,
  `Order.isDirectedComplete_of_dirSupClosed`, `Order.scottContinuous_subtypeVal_of_dirSupClosed`,
  `Order.scottContinuous_subtypeMk_of_val`: separate-to-joint Scott-continuity and
  sub-dcpo (`DirSupClosed`) API.
- `Order.SubprobValuation.indicatorOpen`, `Order.SubprobValuation.choquetIntegral_indicatorOpen`,
  `Order.SubprobValuation.choquetIntegral_avg`, `Order.SubprobValuation.choquetIntegral_midpoint`:
  indicator identity and finite averaging linearity of Choquet integration.
- `Order.SubprobValuation.diracHom`, `Order.SubprobValuation.kleisliExtend`,
  `Order.SubprobValuation.kleisliExtend_dirac`, `Order.SubprobValuation.kleisliExtend_unit`,
  `Order.SubprobValuation.kleisliExtend_comp`, `Order.SubprobValuation.map`,
  `Order.SubprobValuation.join`, `Order.subprobValuationFunctor`, `Order.subprobValuationMonad`:
  the probabilistic subprobability valuation monad on `Order.DcpoCat`.
-/

@[expose] public section

universe u v

namespace Order

open CategoryTheory TopologicalSpace PaperLib

/-! ### 1. Separate-to-Joint Scott-Continuity and Sub-dcpo (`DirSupClosed`) API -/

section ScottProdAndSubDcpo

/-- A map `f : P × Q → R` between preorders is jointly Scott-continuous if and only if it is
separately Scott-continuous in each coordinate. -/
theorem scottContinuous_prod_iff {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    {f : P × Q → R} :
    ScottContinuous f ↔
      (∀ q : Q, ScottContinuous (fun p : P ↦ f (p, q))) ∧
      (∀ p : P, ScottContinuous (fun q : Q ↦ f (p, q))) := by
  constructor
  · intro hf
    exact ⟨fun q ↦ (ScottContinuous.id.prodMk (ScottContinuous.const q)).comp hf,
      fun p ↦ ((ScottContinuous.const p).prodMk ScottContinuous.id).comp hf⟩
  · rintro ⟨hf1, hf2⟩ S hSne hSdir ⟨p₀, q₀⟩ hSlub
    have hS1_ne : (Prod.fst '' S).Nonempty := hSne.image Prod.fst
    have hS1_dir : DirectedOn (· ≤ ·) (Prod.fst '' S) :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h.1)
    have hS1_lub : IsLUB (Prod.fst '' S) p₀ := (isLUB_prod.mp hSlub).1
    have hS2_ne : (Prod.snd '' S).Nonempty := hSne.image Prod.snd
    have hS2_dir : DirectedOn (· ≤ ·) (Prod.snd '' S) :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h.2)
    have hS2_lub : IsLUB (Prod.snd '' S) q₀ := (isLUB_prod.mp hSlub).2
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨p, q⟩, hpqS, rfl⟩
      have hle : (p, q) ≤ (p₀, q₀) := hSlub.1 hpqS
      exact ((hf1 q).monotone hle.1).trans ((hf2 p₀).monotone hle.2)
    · intro b hb
      refine (hf1 q₀ hS1_ne hS1_dir hS1_lub).2 ?_
      rintro _ ⟨_, ⟨⟨p, q₁⟩, hpq₁S, rfl⟩, rfl⟩
      refine (hf2 p hS2_ne hS2_dir hS2_lub).2 ?_
      rintro _ ⟨_, ⟨⟨p₂, q⟩, hp₂qS, rfl⟩, rfl⟩
      obtain ⟨⟨p₃, q₃⟩, hp₃S, h13, h23⟩ := hSdir (p, q₁) hpq₁S (p₂, q) hp₂qS
      exact (((hf1 q).monotone h13.1).trans ((hf2 p₃).monotone h23.2)).trans
        (hb ⟨(p₃, q₃), hp₃S, rfl⟩)

/-- The preimage of a directed-supremum-closed set under a Scott-continuous map is
directed-supremum-closed. -/
theorem dirSupClosed_preimage {P Q : Type*} [Preorder P] [Preorder Q] {f : P → Q}
    (hf : ScottContinuous f) {S : Set Q} (hS : DirSupClosed S) :
    DirSupClosed (f ⁻¹' S) := by
  intro A hAS hAne hAdir u hAu
  exact hS (Set.image_subset_iff.mpr hAS) (hAne.image f)
    (directedOn_image.mpr (hAdir.mono fun _ _ h ↦ hf.monotone h)) (hf hAne hAdir hAu)

/-- The equalizer `{x | f x = g x}` of two Scott-continuous maps into a partial order is
directed-supremum-closed. -/
theorem dirSupClosed_eqLocus {P Q : Type*} [Preorder P] [PartialOrder Q] {f g : P → Q}
    (hf : ScottContinuous f) (hg : ScottContinuous g) :
    DirSupClosed {x : P | f x = g x} := by
  intro A hA hAne hAdir u hAu
  have hflub := hf hAne hAdir hAu
  have hglub := hg hAne hAdir hAu
  have himg : f '' A = g '' A := Set.image_congr fun x hx ↦ hA hx
  rw [himg] at hflub
  exact hflub.unique hglub

/-- Every directed-supremum-closed subset of a dcpo inherits directed-completeness. -/
theorem isDirectedComplete_of_dirSupClosed {D : Type*} [PartialOrder D] [IsDirectedComplete D]
    {S : Set D} (hS : DirSupClosed S) : IsDirectedComplete S where
  exists_isLUB A hAne hAdir := by
    let A' : Set D := Subtype.val '' A
    have hA'S : A' ⊆ S := Set.image_subset_iff.mpr fun x _ ↦ x.2
    have hA'ne : A'.Nonempty := hAne.image Subtype.val
    have hA'dir : DirectedOn (· ≤ ·) A' := directedOn_image.mpr (hAdir.mono fun _ _ h ↦ h)
    let u : D := Order.directedSup A' hA'ne hA'dir
    have hu : IsLUB A' u := Order.isLUB_directedSup hA'ne hA'dir
    refine ⟨⟨u, hS hA'S hA'ne hA'dir hu⟩, ?_, ?_⟩
    · intro x hx; exact hu.1 ⟨x, hx, rfl⟩
    · intro b hb; exact hu.2 (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)

/-- The subtype inclusion `S → D` of a directed-supremum-closed subset of a dcpo is
Scott-continuous. -/
theorem scottContinuous_subtypeVal_of_dirSupClosed {D : Type*} [PartialOrder D]
    [IsDirectedComplete D] {S : Set D} (hS : DirSupClosed S) :
    ScottContinuous (Subtype.val : S → D) := by
  intro A hAne hAdir u hAu
  let A' : Set D := Subtype.val '' A
  have hA'S : A' ⊆ S := Set.image_subset_iff.mpr fun x _ ↦ x.2
  have hA'ne : A'.Nonempty := hAne.image Subtype.val
  have hA'dir : DirectedOn (· ≤ ·) A' := directedOn_image.mpr (hAdir.mono fun _ _ h ↦ h)
  let w : D := Order.directedSup A' hA'ne hA'dir
  have hw : IsLUB A' w := Order.isLUB_directedSup hA'ne hA'dir
  let wS : S := ⟨w, hS hA'S hA'ne hA'dir hw⟩
  have hwS : IsLUB A wS :=
    ⟨fun x hx ↦ hw.1 ⟨x, hx, rfl⟩,
     fun b hb ↦ hw.2 (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)⟩
  have huw : u = wS := hAu.unique hwS
  rw [huw]
  exact hw

/-- A map into a subtype `S` of a partial order `D` is Scott-continuous if its composition with
`Subtype.val` is Scott-continuous. -/
theorem scottContinuous_subtypeMk_of_val {P D : Type*} [Preorder P] [PartialOrder D]
    {S : Set D} {f : P → S} (hf : ScottContinuous (fun x : P ↦ (f x : D))) :
    ScottContinuous f := by
  intro A hAne hAdir u hAu
  have hlub := hf hAne hAdir hAu
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hxA, rfl⟩
    exact hlub.1 ⟨x, hxA, rfl⟩
  · intro b hb
    exact hlub.2 (by rintro _ ⟨x, hxA, rfl⟩; exact hb ⟨x, hxA, rfl⟩)

end ScottProdAndSubDcpo

/-! ### 2. Indicator Identity and Finite Averaging Linearity of Choquet Integration -/

namespace SubprobValuation

section ChoquetLinearity
variable {X : Type u} [TopologicalSpace X]

/-- Indicator function `1_U : X → [0, 1]` of an open set `U`. -/
noncomputable def indicatorOpen (U : Opens X) : X → Set.Icc (0 : ℝ) 1 :=
  fun x ↦ @ite _ (x ∈ U) (Classical.propDecidable _) 1 0

theorem indicatorOpen_def (U : Opens X) :
    indicatorOpen U = fun x ↦ @ite _ (x ∈ U) (Classical.propDecidable _) 1 0 := by rfl

@[simp, grind =] theorem indicatorOpen_of_mem {U : Opens X} {x : X} (hx : x ∈ U) :
    indicatorOpen U x = 1 := by
  classical
  rw [indicatorOpen_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp, grind =] theorem indicatorOpen_of_not_mem {U : Opens X} {x : X} (hx : x ∉ U) :
    indicatorOpen U x = 0 := by
  classical
  rw [indicatorOpen_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Every superlevel set `{x | t < 1_U(x)}` of an open-set indicator is open. -/
theorem isOpen_superlevel_indicatorOpen (U : Opens X) (t : ℝ) :
    IsOpen {x : X | t < (indicatorOpen U x : ℝ)} := by
  by_cases ht0 : t < 0
  · convert isOpen_univ using 1
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact lt_of_lt_of_le ht0 (indicatorOpen U x).2.1
  · push Not at ht0
    by_cases ht1 : 1 ≤ t
    · convert isOpen_empty using 1
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (indicatorOpen U x).2.2.trans ht1
    · push Not at ht1
      convert U.isOpen using 1
      ext x
      by_cases hx : x ∈ U
      · simp [hx, ht1]
      · simp [hx, ht0]

/-- The Choquet integral of the indicator `1_U` of an open set `U` equals `ν U`. -/
@[simp, grind =] theorem choquetIntegral_indicatorOpen (ν : SubprobValuation X) (U : Opens X) :
    choquetIntegral ν (indicatorOpen U) (isOpen_superlevel_indicatorOpen U) = ν U := by
  apply Subtype.ext
  rw [coe_choquetIntegral]
  have hcongr : ∫ t in (0 : ℝ)..1, (ν (superlevelOpen (indicatorOpen U)
      (isOpen_superlevel_indicatorOpen U) t) : ℝ) = ∫ _ in (0 : ℝ)..1, (ν U : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ ?_
    have hU : superlevelOpen (indicatorOpen U) (isOpen_superlevel_indicatorOpen U) t = U := by
      ext x; simp only [SetLike.mem_coe, mem_superlevelOpen_iff]
      by_cases hx : x ∈ U
      · simp [hx, ht.2]
      · simp [hx, ht.1.le]
    rw [hU]
  rw [hcongr]; simp

/-- The Choquet integral of the constant zero function is `0`. -/
@[simp, grind =] theorem choquetIntegral_const_zero (ν : SubprobValuation X)
    (h0 : ∀ t : ℝ, IsOpen {_x : X | t < ((0 : Set.Icc (0 : ℝ) 1) : ℝ)}) :
    choquetIntegral ν (fun _ ↦ 0) h0 = 0 := by
  apply Subtype.ext
  rw [coe_choquetIntegral]
  have hcongr : ∫ t in (0 : ℝ)..1, (ν (superlevelOpen (fun _ ↦ 0) h0 t) : ℝ) =
      ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ ?_
    have hbot : superlevelOpen (fun _ ↦ 0) h0 t = ⊥ := by
      ext x; simp [not_lt.2 ht.1.le]
    rw [hbot, ν.map_bot]; rfl
  rw [hcongr]; simp

/-- Pointwise equal lower semicontinuous integrands have equal Choquet integrals. -/
theorem choquetIntegral_congr (ν : SubprobValuation X) {f g : X → Set.Icc (0 : ℝ) 1}
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)})
    (hg : ∀ t : ℝ, IsOpen {x : X | t < (g x : ℝ)}) (hfg : ∀ x : X, f x = g x) :
    choquetIntegral ν f hf = choquetIntegral ν g hg := by
  apply Subtype.ext
  rw [coe_choquetIntegral, coe_choquetIntegral]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hU : superlevelOpen f hf t = superlevelOpen g hg t := by
    ext x; simp [hfg x]
  rw [hU]

private lemma antitone_val_superlevel (ν : SubprobValuation X)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)}) :
    Antitone (fun t : ℝ ↦ (ν (superlevelOpen f hf t) : ℝ)) :=
  fun _ _ hst ↦ Subtype.coe_le_coe.2 (ν.monotone (superlevelOpen_antitone f hf hst))

private lemma choquetIntegral_lower_riemann (ν : SubprobValuation X)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)})
    {N : ℕ} (hN : 0 < N) :
    (1 / (N : ℝ)) * (∑ k ∈ Finset.range N,
        (ν (superlevelOpen f hf (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ)) ≤
      (choquetIntegral ν f hf : ℝ) := by
  rw [coe_choquetIntegral]
  let g : ℝ → ℝ := fun t ↦ (ν (superlevelOpen f hf t) : ℝ)
  have hg : Antitone g := antitone_val_superlevel ν f hf
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsplit : ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), g t = ∫ t in (0 : ℝ)..1, g t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
      (f := g) (μ := MeasureTheory.volume) fun _ _ ↦ hg.intervalIntegrable
    simpa [a, div_self hNpos.ne'] using h
  rw [← hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hak : a k ≤ a (k + 1) := div_le_div_of_nonneg_right (by norm_cast; omega) hNpos.le
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hak
    intervalIntegrable_const hg.intervalIntegrable fun t ht ↦ hg ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hdiff : a (k + 1) - a k = 1 / (N : ℝ) := by
    dsimp [a]; push_cast; rw [add_div, add_sub_cancel_left]
  rwa [hdiff] at hle

private lemma choquetIntegral_upper_riemann (ν : SubprobValuation X)
    (f : X → Set.Icc (0 : ℝ) 1) (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)})
    {N : ℕ} (hN : 0 < N) :
    (choquetIntegral ν f hf : ℝ) ≤
      (1 / (N : ℝ)) * (∑ k ∈ Finset.range N,
        (ν (superlevelOpen f hf (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ)) + 1 / (N : ℝ) := by
  rw [coe_choquetIntegral]
  let g : ℝ → ℝ := fun t ↦ (ν (superlevelOpen f hf t) : ℝ)
  have hg : Antitone g := antitone_val_superlevel ν f hf
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsplit : ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), g t = ∫ t in (0 : ℝ)..1, g t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := N)
      (f := g) (μ := MeasureTheory.volume) fun _ _ ↦ hg.intervalIntegrable
    simpa [a, div_self hNpos.ne'] using h
  rw [← hsplit]
  have hterm : ∀ k ∈ Finset.range N, ∫ t in a k..a (k + 1), g t ≤ (1 / (N : ℝ)) * g (a k) := by
    intro k _
    have hak : a k ≤ a (k + 1) := div_le_div_of_nonneg_right (by norm_cast; omega) hNpos.le
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hak
      hg.intervalIntegrable intervalIntegrable_const fun t ht ↦ hg ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hdiff : a (k + 1) - a k = 1 / (N : ℝ) := by
      dsimp [a]; push_cast; rw [add_div, add_sub_cancel_left]
    rwa [hdiff] at hle
  have hsumle : ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), g t ≤
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, g (a k) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hshift : ∑ k ∈ Finset.range N, g (a k) =
      g (a 0) + (∑ k ∈ Finset.range N, g (a (k + 1))) - g (a N) := by
    have h1' : ∑ k ∈ Finset.range N, g (a (k + 1)) + g (a 0) =
        ∑ k ∈ Finset.range (N + 1), g (a k) := by
      rw [Finset.sum_range_succ', add_comm]
    have h2' : ∑ k ∈ Finset.range (N + 1), g (a k) =
        ∑ k ∈ Finset.range N, g (a k) + g (a N) := Finset.sum_range_succ _ N
    linarith
  have hg0 : g (a 0) ≤ 1 := (ν _).2.2
  have hgN : 0 ≤ g (a N) := (ν _).2.1
  have hbound : (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, g (a k) ≤
      (1 / (N : ℝ)) * (∑ k ∈ Finset.range N, g (a (k + 1))) + 1 / (N : ℝ) := by
    rw [hshift]
    have hle' : g (a 0) + (∑ k ∈ Finset.range N, g (a (k + 1))) - g (a N) ≤
        (∑ k ∈ Finset.range N, g (a (k + 1))) + 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle' (one_div_nonneg.2 hNpos.le)
    linarith
  exact hsumle.trans hbound

private lemma stepSum_add_open (ν : SubprobValuation X) (m : ℕ) (s : X → ℕ)
    (hs_open : ∀ k : ℕ, 1 ≤ k → IsOpen {x : X | k ≤ s x}) (hs_le : ∀ x : X, s x ≤ m)
    (B : Opens X) :
    let s' : X → ℕ := fun x ↦ s x + @ite ℕ (x ∈ B) (Classical.propDecidable _) 1 0
    ∃ (hs'_open : ∀ k : ℕ, 1 ≤ k → IsOpen {x : X | k ≤ s' x}),
      (∀ x : X, s' x ≤ m + 1) ∧
      (∑ k ∈ Finset.range (m + 1),
          (ν ⟨{x : X | k + 1 ≤ s' x}, hs'_open (k + 1) (Nat.succ_pos k)⟩ : ℝ)) =
        (∑ k ∈ Finset.range m,
          (ν ⟨{x : X | k + 1 ≤ s x}, hs_open (k + 1) (Nat.succ_pos k)⟩ : ℝ)) + (ν B : ℝ) := by
  classical
  let s' : X → ℕ := fun x ↦ s x + @ite ℕ (x ∈ B) (Classical.propDecidable _) 1 0
  let A : ℕ → Opens X := fun k ↦
    match k with
    | 0 => ⊤
    | j + 1 => ⟨{x : X | j + 1 ≤ s x}, hs_open (j + 1) (Nat.succ_pos j)⟩
  have hA_anti : ∀ k : ℕ, A (k + 1) ≤ A k := by
    intro k x hx
    cases k with
    | zero => trivial
    | succ j => exact Nat.le_of_succ_le hx
  have hA_bot : A (m + 1) = ⊥ := by
    ext x
    change m + 1 ≤ s x ↔ False
    simp only [iff_false, not_le]
    exact Nat.lt_succ_of_le (hs_le x)
  have hset : ∀ k : ℕ, {x : X | k + 1 ≤ s' x} = ((A (k + 1) ⊔ (A k ⊓ B) : Opens X) : Set X) := by
    intro k; ext x
    simp only [s', Set.mem_ofPred_eq, Opens.coe_sup, Opens.coe_inf, Set.mem_union,
      Set.mem_inter_iff, SetLike.mem_coe]
    cases k with
    | zero =>
      change 1 ≤ s x + @ite ℕ (x ∈ B) (Classical.propDecidable _) 1 0 ↔
        1 ≤ s x ∨ x ∈ (⊤ : Opens X) ∧ x ∈ B
      by_cases hx : x ∈ B
      · simp [hx]
      · simp [hx]
    | succ j =>
      change (j + 1) + 1 ≤ s x + @ite ℕ (x ∈ B) (Classical.propDecidable _) 1 0 ↔
        (j + 1) + 1 ≤ s x ∨ (j + 1) ≤ s x ∧ x ∈ B
      by_cases hx : x ∈ B
      · simp only [hx, ite_true, and_true]
        constructor
        · intro h; exact Or.inr (by omega)
        · rintro (h | h) <;> omega
      · simp only [hx, ite_false, add_zero]
        exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun ⟨_, hB⟩ ↦ False.elim hB⟩
  have hs'_open : ∀ k : ℕ, 1 ≤ k → IsOpen {x : X | k ≤ s' x} := by
    intro k hk
    cases k with
    | zero => exact absurd hk (by omega)
    | succ j => rw [hset j]; exact (A (j + 1) ⊔ (A j ⊓ B)).isOpen
  have hs'_le : ∀ x : X, s' x ≤ m + 1 := by
    intro x; dsimp [s']; split_ifs <;> have := hs_le x <;> omega
  refine ⟨hs'_open, hs'_le, ?_⟩
  have hstep : ∀ k : ℕ,
      (ν ⟨{x : X | k + 1 ≤ s' x}, hs'_open (k + 1) (Nat.succ_pos k)⟩ : ℝ) =
        (ν (A (k + 1)) : ℝ) + ((ν (A k ⊓ B) : ℝ) - (ν (A (k + 1) ⊓ B) : ℝ)) := by
    intro k
    have hO : (⟨{x : X | k + 1 ≤ s' x}, hs'_open (k + 1) (Nat.succ_pos k)⟩ : Opens X) =
        A (k + 1) ⊔ (A k ⊓ B) := SetLike.ext' (hset k)
    have hinf : A (k + 1) ⊓ (A k ⊓ B) = A (k + 1) ⊓ B := by
      ext x; simp only [SetLike.mem_coe, Opens.coe_inf, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hA_anti k h1, h3⟩⟩
    have hm := ν.modular (A (k + 1)) (A k ⊓ B)
    rw [hinf] at hm
    rw [hO]
    linarith
  have hsum_eq : ∑ k ∈ Finset.range (m + 1),
      (ν ⟨{x : X | k + 1 ≤ s' x}, hs'_open (k + 1) (Nat.succ_pos k)⟩ : ℝ) =
      (∑ k ∈ Finset.range (m + 1), (ν (A (k + 1)) : ℝ)) +
        ∑ k ∈ Finset.range (m + 1), ((ν (A k ⊓ B) : ℝ) - (ν (A (k + 1) ⊓ B) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hstep k
  rw [hsum_eq, Finset.sum_range_succ, hA_bot, ν.map_bot, Set.Icc.coe_zero, add_zero,
    Finset.sum_range_sub' (fun k ↦ (ν (A k ⊓ B) : ℝ)) (m + 1), hA_bot]
  have htop : A 0 ⊓ B = B := top_inf_eq B
  have hbot : (⊥ : Opens X) ⊓ B = ⊥ := bot_inf_eq B
  rw [htop, hbot, ν.map_bot, Set.Icc.coe_zero, sub_zero]

private lemma stepSum_fin_opens (ν : SubprobValuation X) :
    ∀ (m : ℕ) (B : Fin m → Opens X),
      let s : X → ℕ := fun x ↦ ∑ i : Fin m, @ite ℕ (x ∈ B i) (Classical.propDecidable _) 1 0
      ∃ (hs_open : ∀ k : ℕ, 1 ≤ k → IsOpen {x : X | k ≤ s x}),
        (∀ x : X, s x ≤ m) ∧
        (∑ k ∈ Finset.range m,
            (ν ⟨{x : X | k + 1 ≤ s x}, hs_open (k + 1) (Nat.succ_pos k)⟩ : ℝ)) =
          ∑ i : Fin m, (ν (B i) : ℝ) := by
  classical
  intro m
  induction m with
  | zero =>
    intro B
    refine ⟨fun k hk ↦ ?_, fun _ ↦ Nat.zero_le 0, by simp⟩
    convert isOpen_empty using 1
    ext x; simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_le]; omega
  | succ m ih =>
    intro B
    obtain ⟨hs_open, hs_le, hsum⟩ := ih (fun i : Fin m ↦ B i.castSucc)
    obtain ⟨hs'_open, hs'_le, hsum'⟩ := stepSum_add_open ν m
      (fun x ↦ ∑ i : Fin m, @ite ℕ (x ∈ B i.castSucc) (Classical.propDecidable _) 1 0)
      hs_open hs_le (B (Fin.last m))
    have hseq : (fun x : X ↦ ∑ i : Fin (m + 1), @ite ℕ (x ∈ B i) (Classical.propDecidable _) 1 0) =
        (fun x : X ↦ (∑ i : Fin m, @ite ℕ (x ∈ B i.castSucc) (Classical.propDecidable _) 1 0) +
          @ite ℕ (x ∈ B (Fin.last m)) (Classical.propDecidable _) 1 0) := by
      funext x; exact Fin.sum_univ_castSucc _
    refine ⟨hseq ▸ hs'_open, hseq ▸ hs'_le, ?_⟩
    have hsum_cast :
        (∑ k ∈ Finset.range (m + 1),
            (ν ⟨{x : X | k + 1 ≤ ∑ i : Fin (m + 1),
              @ite ℕ (x ∈ B i) (Classical.propDecidable _) 1 0},
              (hseq ▸ hs'_open) (k + 1) (Nat.succ_pos k)⟩ : ℝ)) =
        (∑ k ∈ Finset.range (m + 1),
            (ν ⟨{x : X | k + 1 ≤ (∑ i : Fin m,
              @ite ℕ (x ∈ B i.castSucc) (Classical.propDecidable _) 1 0) +
              @ite ℕ (x ∈ B (Fin.last m)) (Classical.propDecidable _) 1 0},
              hs'_open (k + 1) (Nat.succ_pos k)⟩ : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact congrArg (fun U : Opens X ↦ (ν U : ℝ))
        (SetLike.ext' (by ext x; change k + 1 ≤ _ ↔ k + 1 ≤ _; rw [congrFun hseq x]))
    rw [hsum_cast, hsum', hsum, Fin.sum_univ_castSucc]

/-- Every superlevel set `{x | t < (1/m) * ∑ i, f i x}` of a finite average of lower
semicontinuous `[0, 1]`-valued functions is open. -/
theorem isOpen_superlevel_avg {m : ℕ} (hm : 0 < m)
    (f : Fin m → X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ (i : Fin m) (t : ℝ), IsOpen {x : X | t < (f i x : ℝ)}) (t : ℝ) :
    IsOpen {x : X | t < (1 / (m : ℝ)) * ∑ i : Fin m, (f i x : ℝ)} := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  set ε : ℝ := (1 / (m : ℝ)) * (∑ i : Fin m, (f i x : ℝ)) - t
  have hε : 0 < ε := sub_pos.2 hx
  refine ⟨⋂ i : Fin m, {y : X | (f i x : ℝ) - ε < (f i y : ℝ)}, ?_,
    isOpen_iInter_of_finite fun i ↦ hf i ((f i x : ℝ) - ε),
    Set.mem_iInter.2 fun i ↦ show (f i x : ℝ) - ε < (f i x : ℝ) from sub_lt_self _ hε⟩
  intro y hy
  have hyi : ∀ i : Fin m, (f i x : ℝ) - ε < (f i y : ℝ) := fun i ↦ Set.mem_iInter.1 hy i
  have hsum : ∑ i : Fin m, ((f i x : ℝ) - ε) < ∑ i : Fin m, (f i y : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm))
      fun i _ ↦ hyi i
  have hmul : (1 / (m : ℝ)) * ∑ i : Fin m, ((f i x : ℝ) - ε) <
      (1 / (m : ℝ)) * ∑ i : Fin m, (f i y : ℝ) :=
    mul_lt_mul_of_pos_left hsum (one_div_pos.2 hmpos)
  have hcalc : (1 / (m : ℝ)) * ∑ i : Fin m, ((f i x : ℝ) - ε) = t := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
    dsimp [ε]
    field_simp
    ring
  rwa [hcalc] at hmul

private lemma count_superlevel_bounds (v : Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) :
    let a : ℕ := ∑ k : Fin N,
      @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ)) (Classical.propDecidable _) 1 0
    ((a : ℝ) / (N : ℝ) ≤ (v : ℝ)) ∧
    (0 < a → (a : ℝ) / (N : ℝ) < (v : ℝ)) ∧
    ((v : ℝ) ≤ ((a : ℝ) + 1) / (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  set a : ℕ := ∑ k : Fin N,
    @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ)) (Classical.propDecidable _) 1 0
  have ha_eq : a = (Finset.univ.filter fun k : Fin N ↦
      (((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ)).card := by
    rw [Finset.card_filter]
  have ha_le : a ≤ N := by
    rw [ha_eq]; exact (Finset.card_filter_le _ _).trans (by simp)
  have hfilt : ∀ k : Fin N,
      (((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ) ↔ (k : ℕ) < a := by
    intro k
    have hdown : ∀ k₁ k₂ : Fin N, (k₁ : ℕ) ≤ (k₂ : ℕ) →
        (((k₂ : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ) →
        (((k₁ : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ) := fun k₁ k₂ h12 h2 ↦
      lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ h12) hNpos.le)
        h2
    have hcard_eq : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < a).card = a := by
      have hbi : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < a) =
          (Finset.range a).attach.map
            ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.1 x.2) ha_le⟩,
             fun x y h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj ↦ ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨m, hm, hmj⟩ ↦ by rw [← hmj]; exact hm⟩
      rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hset_eq : (Finset.univ.filter fun j : Fin N ↦
          (((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ)) =
        (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < a) := by
      by_contra hne
      have hnot_sub : ¬ ((Finset.univ.filter fun j : Fin N ↦
            (((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ)) ⊆
          (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < a)) := by
        intro hsub
        exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [← ha_eq, hcard_eq]))
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨k₀, hk₀, hk₀_not⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk₀ hk₀_not
      have hsub2 : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ≤ (k₀ : ℕ)) ⊆
          (Finset.univ.filter fun j : Fin N ↦ (((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hdown j k₀ hj hk₀
      have hcard2 : (k₀ : ℕ) + 1 ≤ a := by
        have h1 := Finset.card_le_card hsub2
        rw [← ha_eq] at h1
        have h2 : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ≤ (k₀ : ℕ)).card = (k₀ : ℕ) + 1 := by
          have hbi : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) ≤ (k₀ : ℕ)) =
              (Finset.range ((k₀ : ℕ) + 1)).attach.map
                ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.1 x.2) k₀.2⟩,
                 fun x y h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
            exact ⟨fun hj ↦ ⟨j.1, Nat.lt_succ_of_le hj, Fin.ext rfl⟩,
              fun ⟨m, hm, hmj⟩ ↦ by rw [← hmj]; exact Nat.lt_succ_iff.1 hm⟩
          rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
        omega
      omega
    have hmem := Finset.ext_iff.1 hset_eq k
    simpa [Finset.mem_filter] using hmem
  have hgt : 0 < a → (a : ℝ) / (N : ℝ) < (v : ℝ) := by
    intro hapos
    have hk : a - 1 < N := by omega
    have hmem := (hfilt ⟨a - 1, hk⟩).2 (by dsimp; omega)
    have hcast : (((a - 1 : ℕ) + 1 : ℕ) : ℝ) = (a : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hapos
    simpa [hcast] using hmem
  refine ⟨?_, hgt, ?_⟩
  · by_cases ha0 : a = 0
    · rw [ha0]; simp [v.2.1]
    · exact (hgt (Nat.pos_of_ne_zero ha0)).le
  · by_cases haN : a < N
    · have hnot : ¬ ((((a : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (v : ℝ)) := by
        rw [hfilt ⟨a, haN⟩]; exact lt_irrefl a
      push Not at hnot
      simpa using hnot
    · have ha_eq_N : a = N := by omega
      rw [ha_eq_N]
      have h1 : (1 : ℝ) ≤ ((N : ℝ) + 1) / (N : ℝ) := by
        rw [le_div_iff₀ hNpos]; linarith
      exact v.2.2.trans h1

/-- Finite averaging linearity of Choquet integration in the integrand: for any `m > 0` lower
semicontinuous `[0, 1]`-valued maps `f_0, ..., f_{m-1}`, the Choquet integral of their arithmetic
mean equals the arithmetic mean of their Choquet integrals. -/
theorem choquetIntegral_avg {m : ℕ} (hm : 0 < m) (ν : SubprobValuation X)
    (f : Fin m → X → Set.Icc (0 : ℝ) 1)
    (hf : ∀ (i : Fin m) (t : ℝ), IsOpen {x : X | t < (f i x : ℝ)}) :
    let avg : X → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨(1 / (m : ℝ)) * ∑ i : Fin m, (f i x : ℝ),
        ⟨mul_nonneg (one_div_nonneg.2 (Nat.cast_nonneg m))
            (Finset.sum_nonneg fun i _ ↦ (f i x).2.1),
         by
          have hsum : ∑ i : Fin m, (f i x : ℝ) ≤ (m : ℝ) := by
            calc ∑ i : Fin m, (f i x : ℝ) ≤ ∑ _i : Fin m, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ (f i x).2.2
              _ = (m : ℝ) := by simp
          have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
          rw [one_div_mul_eq_div, div_le_one hmpos]; exact hsum⟩⟩
    (choquetIntegral ν avg (isOpen_superlevel_avg hm f hf) : ℝ) =
      (1 / (m : ℝ)) * ∑ i : Fin m, (choquetIntegral ν (f i) (hf i) : ℝ) := by
  classical
  intro avg
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have havg_open : ∀ t : ℝ, IsOpen {x : X | t < (avg x : ℝ)} := isOpen_superlevel_avg hm f hf
  set lhs : ℝ := (choquetIntegral ν avg havg_open : ℝ)
  set rhs : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, (choquetIntegral ν (f i) (hf i) : ℝ)
  suffices hclose : ∀ N : ℕ, 0 < N → |lhs - rhs| ≤ 2 / (N : ℝ) by
    by_contra hne
    have hpos : 0 < |lhs - rhs| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / |lhs - rhs|)
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
      subst hN0; simp at hN; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hpos]
    have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
    have hlt : 2 / (N : ℝ) < |lhs - rhs| := by
      rw [div_lt_iff₀ hNreal]
      have h' := (div_lt_iff₀ hpos).1 hN
      linarith
    linarith [hclose N hNpos]
  intro N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hmN : 0 < m * N := Nat.mul_pos hm hN
  have hmNpos : (0 : ℝ) < ((m * N : ℕ) : ℝ) := Nat.cast_pos.2 hmN
  let e : Fin (m * N) ≃ Fin m × Fin N := finProdFinEquiv.symm
  let B : Fin (m * N) → Opens X := fun p ↦
    superlevelOpen (f (e p).1) (hf (e p).1) ((((e p).2 : ℕ) + 1 : ℕ) / (N : ℝ))
  obtain ⟨hs_open, _, hstep_eq⟩ := stepSum_fin_opens ν (m * N) B
  let s : X → ℕ := fun x ↦ ∑ p : Fin (m * N), @ite ℕ (x ∈ B p) (Classical.propDecidable _) 1 0
  let Lf : Fin m → ℝ := fun i ↦
    (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
      (ν (superlevelOpen (f i) (hf i) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ)
  let Lavg : ℝ := (1 / ((m * N : ℕ) : ℝ)) * ∑ j ∈ Finset.range (m * N),
    (ν (superlevelOpen avg havg_open (((j + 1 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ))) : ℝ)
  have hsumB : ∑ p : Fin (m * N), (ν (B p) : ℝ) =
      (N : ℝ) * ∑ i : Fin m, Lf i := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [Lf, B]
    rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul]
    have hsimp : ∑ y : Fin N, (ν (superlevelOpen (f (e (e.symm (i, y))).1)
          (hf (e (e.symm (i, y))).1)
          ((((e (e.symm (i, y))).2 : ℕ) + 1 : ℕ) / (N : ℝ))) : ℝ) =
        ∑ y : Fin N, (ν (superlevelOpen (f i) (hf i) (((y : ℕ) + 1 : ℕ) / (N : ℝ))) : ℝ) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [e, Equiv.apply_symm_apply]
    rw [hsimp, Fin.sum_univ_eq_sum_range
      (fun k ↦ (ν (superlevelOpen (f i) (hf i) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ)) N]
  have hstep_div : (1 / ((m * N : ℕ) : ℝ)) * (∑ j ∈ Finset.range (m * N),
      (ν ⟨{x : X | j + 1 ≤ s x}, hs_open (j + 1) (Nat.succ_pos j)⟩ : ℝ)) =
      (1 / (m : ℝ)) * ∑ i : Fin m, Lf i := by
    rw [hstep_eq, hsumB]
    push_cast
    field_simp
  have hs_split : ∀ x : X, s x = ∑ i : Fin m,
      ∑ k : Fin N, @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (f i x : ℝ))
        (Classical.propDecidable _) 1 0 := by
    intro x
    change ∑ p : Fin (m * N), @ite ℕ (x ∈ B p) (Classical.propDecidable _) 1 0 = _
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [B]
    simp only [e, Equiv.apply_symm_apply, mem_superlevelOpen_iff]
  have hs_lt_avg : ∀ x : X, 0 < s x →
      (s x : ℝ) / ((m * N : ℕ) : ℝ) < (avg x : ℝ) := by
    intro x hspos
    rw [hs_split x] at hspos ⊢
    have hex : ∃ i₀ : Fin m, 0 < ∑ k : Fin N,
        @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (f i₀ x : ℝ))
          (Classical.propDecidable _) 1 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin m, ∑ k : Fin N,
          @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (f i x : ℝ))
            (Classical.propDecidable _) 1 0 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
      omega
    rcases hex with ⟨i₀, hi₀⟩
    have hsum_lt : ∑ i : Fin m, ((∑ k : Fin N,
          @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (f i x : ℝ))
            (Classical.propDecidable _) 1 0 : ℕ) : ℝ) / (N : ℝ) <
        ∑ i : Fin m, (f i x : ℝ) :=
      Finset.sum_lt_sum (fun i _ ↦ (count_superlevel_bounds (f i x) hN).1)
        ⟨i₀, Finset.mem_univ i₀, (count_superlevel_bounds (f i₀ x) hN).2.1 hi₀⟩
    have hmul := mul_lt_mul_of_pos_left hsum_lt (one_div_pos.2 hmpos)
    have hsimp : (1 / (m : ℝ)) * ∑ i : Fin m, ((∑ k : Fin N,
          @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (f i x : ℝ))
            (Classical.propDecidable _) 1 0 : ℕ) : ℝ) / (N : ℝ) =
        ((∑ i : Fin m, ∑ k : Fin N,
          @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (f i x : ℝ))
            (Classical.propDecidable _) 1 0 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ) := by
      rw [← Finset.sum_div, Nat.cast_sum, Nat.cast_mul]
      field_simp
    rwa [hsimp] at hmul
  have havg_le_s : ∀ x : X, (avg x : ℝ) ≤ ((s x : ℝ) + (m : ℝ)) / ((m * N : ℕ) : ℝ) := by
    intro x
    have hsum_le : ∑ i : Fin m, (f i x : ℝ) ≤
        ∑ i : Fin m, (((∑ k : Fin N,
          @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (f i x : ℝ))
            (Classical.propDecidable _) 1 0 : ℕ) : ℝ) + 1) / (N : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (count_superlevel_bounds (f i x) hN).2.2
    have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 hmpos.le)
    have hsimp : (1 / (m : ℝ)) * ∑ i : Fin m, (((∑ k : Fin N,
          @ite ℕ ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) < (f i x : ℝ))
            (Classical.propDecidable _) 1 0 : ℕ) : ℝ) + 1) / (N : ℝ) =
        ((s x : ℝ) + (m : ℝ)) / ((m * N : ℕ) : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hs_split x, Nat.cast_sum, Nat.cast_mul]
      field_simp
    exact hmul.trans_eq hsimp
  have hlow_step : (1 / (m : ℝ)) * ∑ i : Fin m, Lf i ≤ Lavg := by
    rw [← hstep_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (one_div_nonneg.2 hmNpos.le)
    refine Subtype.coe_le_coe.2 (ν.monotone fun x hx ↦ ?_)
    have hj : j + 1 ≤ s x := hx
    have hle : (((j + 1 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ)) ≤ (s x : ℝ) / ((m * N : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hj) hmNpos.le
    exact lt_of_le_of_lt hle (hs_lt_avg x (by omega))
  have hup_step : Lavg - 1 / (N : ℝ) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, Lf i := by
    rw [← hstep_div]
    have hsub : ∀ j ∈ Finset.range (m * N),
        (ν (superlevelOpen avg havg_open
          ((((j + m : ℕ) : ℝ)) / ((m * N : ℕ) : ℝ))) : ℝ) ≤
        (ν ⟨{x : X | j + 1 ≤ s x}, hs_open (j + 1) (Nat.succ_pos j)⟩ : ℝ) := by
      intro j _
      refine Subtype.coe_le_coe.2 (ν.monotone fun x hx ↦ ?_)
      have hlt : ((j + m : ℕ) : ℝ) / ((m * N : ℕ) : ℝ) < (avg x : ℝ) := hx
      have hlt2 : ((j + m : ℕ) : ℝ) / ((m * N : ℕ) : ℝ) <
          ((s x : ℝ) + (m : ℝ)) / ((m * N : ℕ) : ℝ) := lt_of_lt_of_le hlt (havg_le_s x)
      have hlt3 : ((j + m : ℕ) : ℝ) < (s x : ℝ) + (m : ℝ) :=
        (div_lt_div_iff_of_pos_right hmNpos).1 hlt2
      have hlt4 : (j : ℝ) < (s x : ℝ) := by push_cast at hlt3; linarith
      have hlt5 : j < s x := Nat.cast_lt.1 hlt4
      exact hlt5
    have hsum_le := Finset.sum_le_sum hsub
    have hshift_sum : ∑ j ∈ Finset.range (m * N),
          (ν (superlevelOpen avg havg_open (((j + 1 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ))) : ℝ) ≤
        (∑ j ∈ Finset.range (m * N),
          (ν (superlevelOpen avg havg_open (((j + m : ℕ) : ℝ) / ((m * N : ℕ) : ℝ))) : ℝ)) +
          (m : ℝ) := by
      have hm1 : m - 1 ≤ m * N := (Nat.sub_le m 1).trans (Nat.le_mul_of_pos_right m hN)
      let g : ℕ → ℝ := fun r ↦
        (ν (superlevelOpen avg havg_open (((r + 1 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ))) : ℝ)
      have hg_nonneg : ∀ r, 0 ≤ g r := fun r ↦ (ν _).2.1
      have hg_le1 : ∀ r, g r ≤ 1 := fun r ↦ (ν _).2.2
      have hsplit1 : ∑ r ∈ Finset.range (m * N), g r =
          (∑ r ∈ Finset.range (m - 1), g r) +
            ∑ j ∈ Finset.range (m * N - (m - 1)), g (j + (m - 1)) := by
        have := Finset.sum_range_add g (m - 1) (m * N - (m - 1))
        rw [Nat.add_sub_cancel' hm1] at this
        rw [this]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [add_comm]
      have hhead : ∑ r ∈ Finset.range (m - 1), g r ≤ (m : ℝ) := by
        calc ∑ r ∈ Finset.range (m - 1), g r ≤ ∑ _r ∈ Finset.range (m - 1), (1 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ hg_le1 r
          _ = ((m - 1 : ℕ) : ℝ) := by simp
          _ ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      have htail : ∑ j ∈ Finset.range (m * N - (m - 1)), g (j + (m - 1)) ≤
          ∑ j ∈ Finset.range (m * N), g (j + (m - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
          fun _ _ _ ↦ hg_nonneg _
      have harg : ∀ j : ℕ, g (j + (m - 1)) =
          (ν (superlevelOpen avg havg_open (((j + m : ℕ) : ℝ) / ((m * N : ℕ) : ℝ))) : ℝ) := by
        intro j
        have heq : j + (m - 1) + 1 = j + m := by omega
        exact congrArg (fun r : ℕ ↦
          (ν (superlevelOpen avg havg_open ((r : ℝ) / ((m * N : ℕ) : ℝ))) : ℝ)) heq
      have htail' : ∑ j ∈ Finset.range (m * N), g (j + (m - 1)) =
          ∑ j ∈ Finset.range (m * N),
            (ν (superlevelOpen avg havg_open (((j + m : ℕ) : ℝ) / ((m * N : ℕ) : ℝ))) : ℝ) :=
        Finset.sum_congr rfl fun j _ ↦ harg j
      linarith
    have hbound : ∑ j ∈ Finset.range (m * N),
          (ν (superlevelOpen avg havg_open (((j + 1 : ℕ) : ℝ) / ((m * N : ℕ) : ℝ))) : ℝ) ≤
        (∑ j ∈ Finset.range (m * N),
          (ν ⟨{x : X | j + 1 ≤ s x}, hs_open (j + 1) (Nat.succ_pos j)⟩ : ℝ)) + (m : ℝ) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbound (one_div_nonneg.2 hmNpos.le)
    rw [mul_add] at hmul
    have hfrac : (1 / ((m * N : ℕ) : ℝ)) * (m : ℝ) = 1 / (N : ℝ) := by
      push_cast; field_simp
    linarith
  have hLf_low : ∀ i : Fin m, Lf i ≤ (choquetIntegral ν (f i) (hf i) : ℝ) := fun i ↦
    choquetIntegral_lower_riemann ν (f i) (hf i) hN
  have hLf_up : ∀ i : Fin m, (choquetIntegral ν (f i) (hf i) : ℝ) ≤ Lf i + 1 / (N : ℝ) := fun i ↦
    choquetIntegral_upper_riemann ν (f i) (hf i) hN
  have hLavg_low : Lavg ≤ lhs := choquetIntegral_lower_riemann ν avg havg_open hmN
  have hLavg_up : lhs ≤ Lavg + 1 / ((m * N : ℕ) : ℝ) :=
    choquetIntegral_upper_riemann ν avg havg_open hmN
  have havgLf_le_rhs : (1 / (m : ℝ)) * ∑ i : Fin m, Lf i ≤ rhs := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hLf_low i)
      (one_div_nonneg.2 hmpos.le)
  have hrhs_le_avgLf : rhs ≤ (1 / (m : ℝ)) * (∑ i : Fin m, Lf i) + 1 / (N : ℝ) := by
    have h1 : ∑ i : Fin m, (choquetIntegral ν (f i) (hf i) : ℝ) ≤
        ∑ i : Fin m, (Lf i + 1 / (N : ℝ)) := Finset.sum_le_sum fun i _ ↦ hLf_up i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hmpos.le)
    rw [mul_add, ← mul_assoc, one_div_mul_cancel hmpos.ne', one_mul] at h2
    exact h2
  have hmN_inv : 1 / ((m * N : ℕ) : ℝ) ≤ 1 / (N : ℝ) := by
    apply one_div_le_one_div_of_le hNpos
    exact_mod_cast Nat.le_mul_of_pos_left N hm
  have h2N : (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
  have h1N : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Midpoint linearity of Choquet integration in the integrand. -/
theorem choquetIntegral_midpoint (ν : SubprobValuation X) {f g : X → Set.Icc (0 : ℝ) 1}
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)})
    (hg : ∀ t : ℝ, IsOpen {x : X | t < (g x : ℝ)}) :
    let mid : X → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨((f x : ℝ) + (g x : ℝ)) / 2,
        ⟨by linarith [(f x).2.1, (g x).2.1], by linarith [(f x).2.2, (g x).2.2]⟩⟩
    ∃ (hmid : ∀ t : ℝ, IsOpen {x : X | t < (mid x : ℝ)}),
      (choquetIntegral ν mid hmid : ℝ) =
        ((choquetIntegral ν f hf : ℝ) + (choquetIntegral ν g hg : ℝ)) / 2 := by
  let pair : Fin 2 → X → Set.Icc (0 : ℝ) 1 := ![f, g]
  have hpair : ∀ (i : Fin 2) (t : ℝ), IsOpen {x : X | t < (pair i x : ℝ)} := by
    intro i t; fin_cases i
    · exact hf t
    · exact hg t
  have havg := choquetIntegral_avg (by decide : 0 < 2) ν pair hpair
  have hfun : ∀ x : X,
      (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, (pair i x : ℝ) = ((f x : ℝ) + (g x : ℝ)) / 2 := by
    intro x; simp [pair, Fin.sum_univ_two]; ring
  have hmid : ∀ t : ℝ, IsOpen {x : X | t < (((f x : ℝ) + (g x : ℝ)) / 2)} := by
    intro t
    convert isOpen_superlevel_avg (by decide : 0 < 2) pair hpair t using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [hfun x]
  refine ⟨hmid, ?_⟩
  have hcongr : choquetIntegral ν
      (fun x ↦ ⟨((f x : ℝ) + (g x : ℝ)) / 2,
        ⟨by linarith [(f x).2.1, (g x).2.1], by linarith [(f x).2.2, (g x).2.2]⟩⟩) hmid =
      choquetIntegral ν
        (fun x ↦ ⟨(1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, (pair i x : ℝ),
          ⟨mul_nonneg (one_div_nonneg.2 (Nat.cast_nonneg 2))
              (Finset.sum_nonneg fun i _ ↦ (pair i x).2.1),
           by
            have hsum : ∑ i : Fin 2, (pair i x : ℝ) ≤ (2 : ℝ) := by
              calc ∑ i : Fin 2, (pair i x : ℝ) ≤ ∑ _i : Fin 2, (1 : ℝ) :=
                    Finset.sum_le_sum fun i _ ↦ (pair i x).2.2
                _ = (2 : ℝ) := by simp
            have h2pos : (0 : ℝ) < (2 : ℕ) := by norm_num
            rw [one_div_mul_eq_div, div_le_one h2pos]; exact hsum⟩⟩)
        (isOpen_superlevel_avg (by decide : 0 < 2) pair hpair) :=
    choquetIntegral_congr ν _ _ fun x ↦ Subtype.ext (hfun x).symm
  rw [hcongr]
  dsimp only at havg
  rw [havg]
  simp only [Fin.sum_univ_two, pair, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  ring

private lemma choquetIntegral_le_add_of_le_add (ν : SubprobValuation X)
    {f g : X → Set.Icc (0 : ℝ) 1}
    (hf : ∀ t : ℝ, IsOpen {x : X | t < (f x : ℝ)})
    (hg : ∀ t : ℝ, IsOpen {x : X | t < (g x : ℝ)})
    {c : ℝ} (hc : 0 ≤ c) (hfg : ∀ x : X, (f x : ℝ) ≤ (g x : ℝ) + c) :
    (choquetIntegral ν f hf : ℝ) ≤ (choquetIntegral ν g hg : ℝ) + c := by
  by_cases hc1 : 1 ≤ c
  · linarith [(choquetIntegral ν f hf).2.2, (choquetIntegral ν g hg).2.1]
  · push Not at hc1
    rw [coe_choquetIntegral, coe_choquetIntegral]
    have hif1 : IntervalIntegrable (fun t : ℝ ↦ (ν (superlevelOpen f hf t) : ℝ))
        MeasureTheory.volume 0 c := (antitone_val_superlevel ν f hf).intervalIntegrable
    have hif2 : IntervalIntegrable (fun t : ℝ ↦ (ν (superlevelOpen f hf t) : ℝ))
        MeasureTheory.volume c 1 := (antitone_val_superlevel ν f hf).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hif1 hif2]
    have hpart1 : ∫ t in (0 : ℝ)..c, (ν (superlevelOpen f hf t) : ℝ) ≤ c := by
      have h := intervalIntegral.integral_mono_on hc hif1 intervalIntegrable_const
        fun t _ ↦ (ν (superlevelOpen f hf t)).2.2
      simpa using h
    have hpart2 : ∫ t in c..1, (ν (superlevelOpen f hf t) : ℝ) ≤
        ∫ t in (0 : ℝ)..1, (ν (superlevelOpen g hg t) : ℝ) := by
      have hshift : ∫ t in c..1, (ν (superlevelOpen f hf t) : ℝ) =
          ∫ u in (0 : ℝ)..(1 - c), (ν (superlevelOpen f hf (u + c)) : ℝ) := by
        have h := intervalIntegral.integral_comp_add_right
          (f := fun t : ℝ ↦ (ν (superlevelOpen f hf t) : ℝ)) (a := (0 : ℝ)) (b := 1 - c) c
        simpa [zero_add, sub_add_cancel] using h.symm
      rw [hshift]
      have hmono : ∫ u in (0 : ℝ)..(1 - c), (ν (superlevelOpen f hf (u + c)) : ℝ) ≤
          ∫ u in (0 : ℝ)..(1 - c), (ν (superlevelOpen g hg u) : ℝ) := by
        refine intervalIntegral.integral_mono_on (sub_nonneg.2 hc1.le)
          ((antitone_val_superlevel ν f hf).comp_monotone
            (monotone_id.add_const c)).intervalIntegrable
          (antitone_val_superlevel ν g hg).intervalIntegrable fun u _ ↦ ?_
        exact Subtype.coe_le_coe.2 (ν.monotone fun x hx ↦ by
          change u < (g x : ℝ); change u + c < (f x : ℝ) at hx; linarith [hfg x])
      have hig1 : IntervalIntegrable (fun u : ℝ ↦ (ν (superlevelOpen g hg u) : ℝ))
          MeasureTheory.volume 0 (1 - c) := (antitone_val_superlevel ν g hg).intervalIntegrable
      have hig2 : IntervalIntegrable (fun u : ℝ ↦ (ν (superlevelOpen g hg u) : ℝ))
          MeasureTheory.volume (1 - c) 1 := (antitone_val_superlevel ν g hg).intervalIntegrable
      have hnonneg : 0 ≤ ∫ u in (1 - c)..1, (ν (superlevelOpen g hg u) : ℝ) := by
        have h := intervalIntegral.integral_mono_on (by linarith : 1 - c ≤ 1)
          intervalIntegrable_const hig2 fun u _ ↦ (ν (superlevelOpen g hg u)).2.1
        simpa using h
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hig1 hig2
      linarith
    linarith

end ChoquetLinearity

/-! ### 3. Kleisli Extension, Functor, and Monad Structure for `DcpoSubprobValuation` -/

section MonadV

/-- The Dirac unit morphism `d ↦ δ_d` as a `ScottContinuousHom D (DcpoSubprobValuation D)`. -/
noncomputable def diracHom (D : Type u) [PartialOrder D] :
    ScottContinuousHom D (DcpoSubprobValuation D) where
  toFun d := dirac (Topology.WithScott.toScott d)
  scottContinuous' S hSne hSdir u hSu := by
    have hpw : ∀ U : Opens (Topology.WithScott D),
        IsLUB ((fun d : D ↦ dirac (Topology.WithScott.toScott d) U) '' S)
          (dirac (Topology.WithScott.toScott u) U) := by
      intro U
      have hU := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).1
        U.isOpen
      refine ⟨?_, ?_⟩
      · rintro _ ⟨d, hdS, rfl⟩
        dsimp only
        by_cases hdU : Topology.WithScott.toScott d ∈ U
        · have huU : Topology.WithScott.toScott u ∈ U := hU.1 (hSu.1 hdS) hdU
          rw [dirac_apply_of_mem hdU, dirac_apply_of_mem huU]
        · rw [dirac_apply_of_not_mem hdU]; exact (dirac _ U).2.1
      · intro b hb
        by_cases huU : Topology.WithScott.toScott u ∈ U
        · rw [dirac_apply_of_mem huU]
          have hS'ne : (Topology.WithScott.toScott '' S).Nonempty := hSne.image _
          have hS'dir : DirectedOn (· ≤ ·) (Topology.WithScott.toScott '' S) :=
            directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h)
          have hS'lub : IsLUB (Topology.WithScott.toScott '' S) (Topology.WithScott.toScott u) :=
            ⟨by rintro _ ⟨d, hd, rfl⟩; exact hSu.1 hd,
             fun c hc ↦ hSu.2 fun d hd ↦ hc ⟨d, hd, rfl⟩⟩
          obtain ⟨_, ⟨d, hdS, rfl⟩, hdU⟩ := hU.2 (Set.mem_univ _) hS'ne hS'dir hS'lub huU
          have hdb : dirac (Topology.WithScott.toScott d) U ≤ b := hb ⟨d, hdS, rfl⟩
          rwa [dirac_apply_of_mem hdU] at hdb
        · rw [dirac_apply_of_not_mem huU]; exact b.2.1
    refine ⟨?_, ?_⟩
    · rintro _ ⟨d, hdS, rfl⟩ U
      exact (hpw U).1 ⟨d, hdS, rfl⟩
    · intro ν hν U
      exact (hpw U).2 (by rintro _ ⟨d, hdS, rfl⟩; exact hν ⟨d, hdS, rfl⟩ U)

theorem diracHom_def (D : Type u) [PartialOrder D] :
    (diracHom D : D → DcpoSubprobValuation D) = fun d ↦ dirac (Topology.WithScott.toScott d) := by
  rfl

@[simp, grind =] theorem diracHom_apply {D : Type u} [PartialOrder D] (d : D) :
    diracHom D d = dirac (Topology.WithScott.toScott d) := by rfl

/-- Given `f : ScottContinuousHom D (DcpoSubprobValuation E)` and a Scott-open `U` in `E`, the
evaluation map `d ↦ f d U` is Scott-continuous `D → [0, 1]`. -/
def evalOpenHom {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E))
    (U : Opens (Topology.WithScott E)) : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) where
  toFun d := f d U
  scottContinuous' S hSne hSdir u hSu := by
    have hfdir : DirectedOn (· ≤ ·) (f '' S) :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ f.monotone h)
    have hflub := f.scottContinuous hSne hSdir hSu
    have hres := isLUB_apply_of_directed (hSne.image f) hfdir hflub U
    simpa [Set.image_image] using hres

theorem evalOpenHom_def {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E))
    (U : Opens (Topology.WithScott E)) :
    (evalOpenHom f U : D → Set.Icc (0 : ℝ) 1) = fun d ↦ f d U := by rfl

@[simp, grind =] theorem evalOpenHom_apply {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E))
    (U : Opens (Topology.WithScott E)) (d : D) :
    evalOpenHom f U d = f d U := by rfl

theorem evalOpenHom_scottContinuous_open {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E)) :
    ScottContinuous (fun U : Opens (Topology.WithScott E) ↦ evalOpenHom f U) := by
  intro S hSne hSdir U hSU
  refine ⟨?_, ?_⟩
  · rintro _ ⟨V, hVS, rfl⟩ d
    exact (f d).monotone (hSU.1 hVS)
  · intro g hg d
    exact ((f d).scottContinuous hSne hSdir hSU).2 (by
      rintro _ ⟨V, hVS, rfl⟩; exact hg ⟨V, hVS, rfl⟩ d)

/-- The **Kleisli extension** of `f : ScottContinuousHom D (DcpoSubprobValuation E)` to a
Scott-continuous map `DcpoSubprobValuation D → DcpoSubprobValuation E` via Choquet integration:
`(kleisliExtend f ν) U = ∫ d, (f d U) dν`. -/
noncomputable def kleisliExtend {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E)) :
    ScottContinuousHom (DcpoSubprobValuation D) (DcpoSubprobValuation E) where
  toFun ν :=
    { toFun := fun U ↦ choquetIntegralScott ν (evalOpenHom f U)
      scottContinuous' := (evalOpenHom_scottContinuous_open f).comp
        (scottContinuous_choquetIntegralScott_right ν)
      map_bot' := by
        have hbot : evalOpenHom f ⊥ = ⟨fun _ ↦ 0, ScottContinuous.const 0⟩ := by
          apply DFunLike.ext; intro d; simp; rfl
        rw [hbot, choquetIntegralScott_def]
        exact choquetIntegral_const_zero ν _
      modular' := fun U V ↦ by
        obtain ⟨hmid1, h1⟩ := choquetIntegral_midpoint ν
          (isOpen_superlevel_of_scottContinuous (evalOpenHom f U).scottContinuous)
          (isOpen_superlevel_of_scottContinuous (evalOpenHom f V).scottContinuous)
        obtain ⟨hmid2, h2⟩ := choquetIntegral_midpoint ν
          (isOpen_superlevel_of_scottContinuous (evalOpenHom f (U ⊔ V)).scottContinuous)
          (isOpen_superlevel_of_scottContinuous (evalOpenHom f (U ⊓ V)).scottContinuous)
        have hceq := choquetIntegral_congr ν hmid1 hmid2 fun x ↦ Subtype.ext <| by
          change (((f (Topology.WithScott.ofScott x) U : ℝ) +
              (f (Topology.WithScott.ofScott x) V : ℝ)) / 2) =
            (((f (Topology.WithScott.ofScott x) (U ⊔ V) : ℝ) +
              (f (Topology.WithScott.ofScott x) (U ⊓ V) : ℝ)) / 2)
          rw [(f (Topology.WithScott.ofScott x)).modular U V]
        have heq : (choquetIntegral ν _ hmid1 : ℝ) = (choquetIntegral ν _ hmid2 : ℝ) :=
          congrArg Subtype.val hceq
        rw [h1, h2] at heq
        change (choquetIntegralScott ν (evalOpenHom f U) : ℝ) +
            (choquetIntegralScott ν (evalOpenHom f V) : ℝ) =
          (choquetIntegralScott ν (evalOpenHom f (U ⊔ V)) : ℝ) +
            (choquetIntegralScott ν (evalOpenHom f (U ⊓ V)) : ℝ)
        rw [choquetIntegralScott_def, choquetIntegralScott_def,
          choquetIntegralScott_def, choquetIntegralScott_def]
        linarith }
  scottContinuous' S hSne hSdir u hSu := by
    have hpw : ∀ U : Opens (Topology.WithScott E),
        IsLUB ((fun ν : DcpoSubprobValuation D ↦
          choquetIntegralScott ν (evalOpenHom f U)) '' S)
          (choquetIntegralScott u (evalOpenHom f U)) :=
      fun U ↦ scottContinuous_choquetIntegralScott_left (evalOpenHom f U) hSne hSdir hSu
    refine ⟨?_, ?_⟩
    · rintro _ ⟨ν, hνS, rfl⟩ U; exact (hpw U).1 ⟨ν, hνS, rfl⟩
    · intro b hb U; exact (hpw U).2 (by rintro _ ⟨ν, hνS, rfl⟩; exact hb ⟨ν, hνS, rfl⟩ U)

theorem kleisliExtend_def {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E))
    (ν : DcpoSubprobValuation D) (U : Opens (Topology.WithScott E)) :
    kleisliExtend f ν U = choquetIntegralScott ν (evalOpenHom f U) := by rfl

@[simp, grind =] theorem kleisliExtend_apply {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E))
    (ν : DcpoSubprobValuation D) (U : Opens (Topology.WithScott E)) :
    kleisliExtend f ν U = choquetIntegralScott ν (evalOpenHom f U) := by rfl

@[simp, grind =] theorem kleisliExtend_zero {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E)) :
    kleisliExtend f zero = zero := ext fun U ↦ by simp

/-- Left Kleisli unit law: `kleisliExtend f (δ_d) = f d`. -/
@[simp, grind =] theorem kleisliExtend_dirac {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E)) (d : D) :
    kleisliExtend f (dirac (Topology.WithScott.toScott d)) = f d :=
  ext fun U ↦ by simp

theorem kleisliExtend_convComb {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E)) (r : Set.Icc (0 : ℝ) 1)
    (ν₁ ν₂ : DcpoSubprobValuation D) :
    kleisliExtend f (BarycentricAlgebra.convComb r ν₁ ν₂) =
      BarycentricAlgebra.convComb r (kleisliExtend f ν₁) (kleisliExtend f ν₂) :=
  ext fun U ↦ by simp [choquetIntegralScott_convComb]

theorem kleisliExtend_finSum {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E)) {ι : Type*} (s : Finset ι)
    (w : ι → Set.Icc (0 : ℝ) 1) (hw : ∑ i ∈ s, (w i : ℝ) ≤ 1)
    (ν : ι → DcpoSubprobValuation D) :
    kleisliExtend f (finSum s w hw ν) = finSum s w hw (fun i ↦ kleisliExtend f (ν i)) :=
  ext fun U ↦ Subtype.ext <| by simp [choquetIntegralScott_finSum]

/-- Right Kleisli unit law: `kleisliExtend diracHom = id`. -/
@[simp, grind =] theorem kleisliExtend_unit (D : Type u) [PartialOrder D] :
    kleisliExtend (diracHom D) = ScottContinuousHom.id (DcpoSubprobValuation D) := by
  apply DFunLike.ext; intro ν; apply SubprobValuation.ext; intro U
  rw [ScottContinuousHom.id_apply, kleisliExtend_apply, choquetIntegralScott_def]
  have hcongr := choquetIntegral_congr ν
    (isOpen_superlevel_of_scottContinuous (evalOpenHom (diracHom D) U).scottContinuous)
    (isOpen_superlevel_indicatorOpen U) fun x ↦ by
      by_cases hx : x ∈ U
      · simp [indicatorOpen_of_mem hx, dirac_apply_of_mem hx]
      · simp [indicatorOpen_of_not_mem hx, dirac_apply_of_not_mem hx]
  rw [hcongr, choquetIntegral_indicatorOpen]

/-- Change-of-variables / associativity formula for Choquet integration along a Kleisli
extension: `∫ e, h e d(kleisliExtend f ν) = ∫ d, (∫ e, h e d(f d)) dν`. -/
theorem choquetIntegralScott_kleisliExtend {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E)) (ν : DcpoSubprobValuation D)
    (h : ScottContinuousHom E (Set.Icc (0 : ℝ) 1)) :
    choquetIntegralScott (kleisliExtend f ν) h =
      choquetIntegralScott ν
        ⟨fun d ↦ choquetIntegralScott (f d) h,
         f.scottContinuous.comp (scottContinuous_choquetIntegralScott_left h)⟩ := by
  apply Subtype.ext
  let ψ : ScottContinuousHom D (Set.Icc (0 : ℝ) 1) :=
    ⟨fun d ↦ choquetIntegralScott (f d) h,
     f.scottContinuous.comp (scottContinuous_choquetIntegralScott_left h)⟩
  set lhs : ℝ := (choquetIntegralScott (kleisliExtend f ν) h : ℝ)
  set rhs : ℝ := (choquetIntegralScott ν ψ : ℝ)
  suffices hclose : ∀ N : ℕ, 0 < N → |lhs - rhs| ≤ 1 / (N : ℝ) by
    by_contra hne
    have hpos : 0 < |lhs - rhs| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |lhs - rhs|)
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
      subst hN0; simp at hN; linarith [div_pos one_pos hpos]
    have hNreal : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
    have hlt : 1 / (N : ℝ) < |lhs - rhs| := by
      rw [div_lt_iff₀ hNreal]; have := (div_lt_iff₀ hpos).1 hN; linarith
    linarith [hclose N hNpos]
  intro N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let hopen := isOpen_superlevel_of_scottContinuous h.scottContinuous
  let U : Fin N → Opens (Topology.WithScott E) := fun k ↦
    superlevelOpen (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
      ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))
  let g : Fin N → Topology.WithScott D → Set.Icc (0 : ℝ) 1 := fun k x ↦
    evalOpenHom f (U k) (Topology.WithScott.ofScott x)
  have hg : ∀ (k : Fin N) (t : ℝ), IsOpen {x : Topology.WithScott D | t < (g k x : ℝ)} :=
    fun k ↦ isOpen_superlevel_of_scottContinuous (evalOpenHom f (U k)).scottContinuous
  let φ : Topology.WithScott D → Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨(1 / (N : ℝ)) * ∑ k : Fin N, (g k x : ℝ),
      ⟨mul_nonneg (one_div_nonneg.2 hNpos.le) (Finset.sum_nonneg fun k _ ↦ (g k x).2.1),
       by
        have hsum : ∑ k : Fin N, (g k x : ℝ) ≤ (N : ℝ) := by
          calc ∑ k : Fin N, (g k x : ℝ) ≤ ∑ _k : Fin N, (1 : ℝ) :=
                Finset.sum_le_sum fun k _ ↦ (g k x).2.2
            _ = (N : ℝ) := by simp
        rw [one_div_mul_eq_div, div_le_one hNpos]; exact hsum⟩⟩
  have hφ_open : ∀ t : ℝ, IsOpen {x : Topology.WithScott D | t < (φ x : ℝ)} :=
    isOpen_superlevel_avg hN g hg
  have hφ_int : (choquetIntegral ν φ hφ_open : ℝ) =
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        (kleisliExtend f ν (superlevelOpen
          (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
          (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ) := by
    have havg := choquetIntegral_avg hN ν g hg
    dsimp only at havg
    rw [havg]
    congr 1
    have hterm : ∑ i : Fin N, (choquetIntegral ν (g i) (hg i) : ℝ) =
        ∑ i : Fin N, (kleisliExtend f ν (superlevelOpen
          (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
          ((((i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦
      (kleisliExtend f ν (superlevelOpen
        (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
        (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ)) N]
  have hlhs_low : (choquetIntegral ν φ hφ_open : ℝ) ≤ lhs := by
    rw [hφ_int]; exact choquetIntegral_lower_riemann (kleisliExtend f ν) _ hopen hN
  have hlhs_up : lhs ≤ (choquetIntegral ν φ hφ_open : ℝ) + 1 / (N : ℝ) := by
    rw [hφ_int]; exact choquetIntegral_upper_riemann (kleisliExtend f ν) _ hopen hN
  have hφ_le_ψ : ∀ x : Topology.WithScott D, φ x ≤ ψ (Topology.WithScott.ofScott x) := by
    intro x
    apply Subtype.coe_le_coe.1
    have hlow := choquetIntegral_lower_riemann (f (Topology.WithScott.ofScott x)) _ hopen hN
    have hrew : (φ x : ℝ) = (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        (f (Topology.WithScott.ofScott x) (superlevelOpen
          (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
          (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ) := by
      dsimp [φ, g, U]
      congr 1
      have hterm : ∑ k : Fin N, (evalOpenHom f (superlevelOpen
            (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
            ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))) (Topology.WithScott.ofScott x) : ℝ) =
          ∑ k : Fin N, (f (Topology.WithScott.ofScott x) (superlevelOpen
            (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
            ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ rfl
      rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦
        (f (Topology.WithScott.ofScott x) (superlevelOpen
          (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
          (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ)) N]
    rw [hrew]; exact hlow
  have hψ_le_φ : ∀ x : Topology.WithScott D,
      (ψ (Topology.WithScott.ofScott x) : ℝ) ≤ (φ x : ℝ) + 1 / (N : ℝ) := by
    intro x
    have hup := choquetIntegral_upper_riemann (f (Topology.WithScott.ofScott x)) _ hopen hN
    have hrew : (φ x : ℝ) = (1 / (N : ℝ)) * ∑ k ∈ Finset.range N,
        (f (Topology.WithScott.ofScott x) (superlevelOpen
          (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
          (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ) := by
      dsimp [φ, g, U]
      congr 1
      have hterm : ∑ k : Fin N, (evalOpenHom f (superlevelOpen
            (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
            ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))) (Topology.WithScott.ofScott x) : ℝ) =
          ∑ k : Fin N, (f (Topology.WithScott.ofScott x) (superlevelOpen
            (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
            ((((k : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ rfl
      rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦
        (f (Topology.WithScott.ofScott x) (superlevelOpen
          (fun e : Topology.WithScott E ↦ h (Topology.WithScott.ofScott e)) hopen
          (((k + 1 : ℕ) : ℝ) / (N : ℝ))) : ℝ)) N]
    rw [hrew]; exact hup
  have hrhs_low : (choquetIntegral ν φ hφ_open : ℝ) ≤ rhs :=
    Subtype.coe_le_coe.2 (choquetIntegral_mono_right ν hφ_open
      (isOpen_superlevel_of_scottContinuous ψ.scottContinuous) hφ_le_ψ)
  have hrhs_up : rhs ≤ (choquetIntegral ν φ hφ_open : ℝ) + 1 / (N : ℝ) :=
    choquetIntegral_le_add_of_le_add ν
      (isOpen_superlevel_of_scottContinuous ψ.scottContinuous) hφ_open
      (one_div_nonneg.2 hNpos.le) hψ_le_φ
  rw [abs_le]
  constructor <;> linarith

/-- Kleisli associativity law for `SubprobValuation.kleisliExtend`. -/
theorem kleisliExtend_comp {D E F : Type u} [PartialOrder D] [PartialOrder E] [PartialOrder F]
    (g : ScottContinuousHom E (DcpoSubprobValuation F))
    (f : ScottContinuousHom D (DcpoSubprobValuation E)) :
    (kleisliExtend g).comp (kleisliExtend f) = kleisliExtend ((kleisliExtend g).comp f) := by
  apply DFunLike.ext; intro ν; apply SubprobValuation.ext; intro W
  simp only [ScottContinuousHom.comp_apply, kleisliExtend_apply]
  rw [choquetIntegralScott_kleisliExtend f ν (evalOpenHom g W)]
  rfl

/-- Preimage of a Scott-open set along a `ScottContinuousHom`. -/
def preimageOpen {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D E) (U : Opens (Topology.WithScott E)) :
    Opens (Topology.WithScott D) :=
  ⟨{x : Topology.WithScott D |
      Topology.WithScott.toScott (f (Topology.WithScott.ofScott x)) ∈ U}, by
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
    have hU := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).1
      U.isOpen
    refine ⟨fun x y hxy hx ↦ hU.1 (f.monotone hxy) hx, fun S _ hSne hSdir u hSu hu ↦ ?_⟩
    have hflub := f.scottContinuous (hSne.image Topology.WithScott.ofScott)
      (directedOn_image.mpr (hSdir.mono fun _ _ h ↦ h))
      ⟨by rintro _ ⟨x, hx, rfl⟩; exact hSu.1 hx,
       fun b hb ↦ hSu.2 fun x hx ↦ hb ⟨x, hx, rfl⟩⟩
    have hS'ne : ((fun x : Topology.WithScott D ↦
        Topology.WithScott.toScott (f (Topology.WithScott.ofScott x))) '' S).Nonempty :=
      hSne.image _
    have hS'dir : DirectedOn (· ≤ ·) ((fun x : Topology.WithScott D ↦
        Topology.WithScott.toScott (f (Topology.WithScott.ofScott x))) '' S) :=
      directedOn_image.mpr (hSdir.mono fun _ _ h ↦ f.monotone h)
    have hS'lub : IsLUB ((fun x : Topology.WithScott D ↦
        Topology.WithScott.toScott (f (Topology.WithScott.ofScott x))) '' S)
        (Topology.WithScott.toScott (f (Topology.WithScott.ofScott u))) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩; exact hflub.1 ⟨Topology.WithScott.ofScott x, ⟨x, hx, rfl⟩, rfl⟩
      · intro b hb; exact hflub.2 (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hb ⟨x, hx, rfl⟩)
    obtain ⟨_, ⟨x, hxS, rfl⟩, hxU⟩ := hU.2 (Set.mem_univ _) hS'ne hS'dir hS'lub hu
    exact ⟨x, hxS, hxU⟩⟩

@[simp, grind =] theorem mem_preimageOpen_iff {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D E) (U : Opens (Topology.WithScott E)) (x : Topology.WithScott D) :
    x ∈ preimageOpen f U ↔ Topology.WithScott.toScott (f (Topology.WithScott.ofScott x)) ∈ U :=
  Iff.rfl

/-- Pushforward (functorial action) of a `ScottContinuousHom D E` on `DcpoSubprobValuation`. -/
noncomputable def map {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D E) :
    ScottContinuousHom (DcpoSubprobValuation D) (DcpoSubprobValuation E) :=
  kleisliExtend ((diracHom E).comp f)

theorem map_def {D E : Type u} [PartialOrder D] [PartialOrder E] (f : ScottContinuousHom D E) :
    map f = kleisliExtend ((diracHom E).comp f) := by rfl

@[simp, grind =] theorem map_apply {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D E) (ν : DcpoSubprobValuation D)
    (U : Opens (Topology.WithScott E)) :
    map f ν U = ν (preimageOpen f U) := by
  rw [map_def, kleisliExtend_apply, choquetIntegralScott_def]
  have hcongr := choquetIntegral_congr ν
    (isOpen_superlevel_of_scottContinuous (evalOpenHom ((diracHom E).comp f) U).scottContinuous)
    (isOpen_superlevel_indicatorOpen (preimageOpen f U)) fun x ↦ by
      by_cases hx : x ∈ preimageOpen f U
      · simp only [evalOpenHom_apply, ScottContinuousHom.comp_apply, diracHom_apply]
        rw [dirac_apply_of_mem (mem_preimageOpen_iff f U x |>.1 hx), indicatorOpen_of_mem hx]
      · simp only [evalOpenHom_apply, ScottContinuousHom.comp_apply, diracHom_apply]
        rw [dirac_apply_of_not_mem (mt (mem_preimageOpen_iff f U x).2 hx),
          indicatorOpen_of_not_mem hx]
  rw [hcongr, choquetIntegral_indicatorOpen]

@[simp, grind =] theorem map_dirac {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D E) (d : D) :
    map f (dirac (Topology.WithScott.toScott d)) = dirac (Topology.WithScott.toScott (f d)) :=
  kleisliExtend_dirac ((diracHom E).comp f) d

@[simp, grind =] theorem map_id (D : Type u) [PartialOrder D] :
    map (ScottContinuousHom.id D) = ScottContinuousHom.id (DcpoSubprobValuation D) :=
  kleisliExtend_unit D

theorem map_comp {D E F : Type u} [PartialOrder D] [PartialOrder E] [PartialOrder F]
    (g : ScottContinuousHom E F) (f : ScottContinuousHom D E) :
    map (g.comp f) = (map g).comp (map f) := by
  apply DFunLike.ext; intro ν; apply SubprobValuation.ext; intro U
  simp [preimageOpen]

/-- Monad multiplication `μ : V (V D) → V D`. -/
noncomputable def join (D : Type u) [PartialOrder D] :
    ScottContinuousHom (DcpoSubprobValuation (DcpoSubprobValuation D)) (DcpoSubprobValuation D) :=
  kleisliExtend (ScottContinuousHom.id (DcpoSubprobValuation D))

theorem join_def (D : Type u) [PartialOrder D] :
    join D = kleisliExtend (ScottContinuousHom.id (DcpoSubprobValuation D)) := by rfl

@[simp, grind =] theorem join_apply {D : Type u} [PartialOrder D]
    (Ξ : DcpoSubprobValuation (DcpoSubprobValuation D)) (U : Opens (Topology.WithScott D)) :
    join D Ξ U = choquetIntegralScott Ξ (evalOpenHom (ScottContinuousHom.id _) U) := by rfl

theorem kleisliExtend_eq_join_comp_map {D E : Type u} [PartialOrder D] [PartialOrder E]
    (f : ScottContinuousHom D (DcpoSubprobValuation E)) :
    kleisliExtend f = (join E).comp (map f) := by
  rw [join_def, map_def, kleisliExtend_comp]
  congr 1
  apply DFunLike.ext; intro d; apply SubprobValuation.ext; intro U
  simp

end MonadV

end SubprobValuation

/-- The continuous subprobability valuation endofunctor `V : DcpoCat ⥤ DcpoCat`. -/
noncomputable def subprobValuationFunctor : DcpoCat.{u} ⥤ DcpoCat.{u} where
  obj D := DcpoCat.of (DcpoSubprobValuation D)
  map f := DcpoCat.ofHom (SubprobValuation.map f.hom)
  map_id D := DcpoCat.hom_ext fun ν ↦ by
    change SubprobValuation.map (ScottContinuousHom.id D) ν = ν
    rw [SubprobValuation.map_id]; rfl
  map_comp f g := DcpoCat.hom_ext fun ν ↦ by
    change SubprobValuation.map (g.hom.comp f.hom) ν =
      SubprobValuation.map g.hom (SubprobValuation.map f.hom ν)
    rw [SubprobValuation.map_comp]; rfl

theorem subprobValuationFunctor_obj (D : DcpoCat.{u}) :
    subprobValuationFunctor.obj D = DcpoCat.of (DcpoSubprobValuation D) := by rfl

@[simp, grind =] theorem subprobValuationFunctor_map_apply {D E : DcpoCat.{u}} (f : D ⟶ E)
    (ν : DcpoSubprobValuation D) :
    (subprobValuationFunctor.map f) ν = SubprobValuation.map f.hom ν := by rfl

/-- The continuous subprobability valuation monad on `Order.DcpoCat`. -/
noncomputable def subprobValuationMonad : CategoryTheory.Monad DcpoCat.{u} where
  toFunctor := subprobValuationFunctor
  η :=
    { app := fun D ↦ DcpoCat.ofHom (SubprobValuation.diracHom D)
      naturality := fun _ _ f ↦ DcpoCat.hom_ext fun d ↦ by
        change SubprobValuation.dirac (Topology.WithScott.toScott (f d)) =
          SubprobValuation.map f.hom (SubprobValuation.dirac (Topology.WithScott.toScott d))
        rw [SubprobValuation.map_dirac] }
  μ :=
    { app := fun D ↦ DcpoCat.ofHom (SubprobValuation.join D)
      naturality := fun D E f ↦ DcpoCat.hom_ext fun Ξ ↦ by
        change SubprobValuation.join E
            (SubprobValuation.map (SubprobValuation.map f.hom) Ξ) =
          SubprobValuation.map f.hom (SubprobValuation.join D Ξ)
        have h1 : (SubprobValuation.join E).comp
            (SubprobValuation.map (SubprobValuation.map f.hom)) =
            SubprobValuation.kleisliExtend (SubprobValuation.map f.hom) :=
          (SubprobValuation.kleisliExtend_eq_join_comp_map _).symm
        have h2 : (SubprobValuation.map f.hom).comp (SubprobValuation.join D) =
            SubprobValuation.kleisliExtend (SubprobValuation.map f.hom) := by
          rw [SubprobValuation.map_def, SubprobValuation.join_def,
            SubprobValuation.kleisliExtend_comp]
          rfl
        exact DFunLike.congr_fun (h1.trans h2.symm) Ξ }
  assoc D := DcpoCat.hom_ext fun Ξ ↦ by
    change SubprobValuation.join D (SubprobValuation.map (SubprobValuation.join D) Ξ) =
      SubprobValuation.join D (SubprobValuation.join (DcpoSubprobValuation D) Ξ)
    have h1 : (SubprobValuation.join D).comp (SubprobValuation.map (SubprobValuation.join D)) =
        SubprobValuation.kleisliExtend (SubprobValuation.join D) :=
      (SubprobValuation.kleisliExtend_eq_join_comp_map _).symm
    have h2 : (SubprobValuation.join D).comp (SubprobValuation.join (DcpoSubprobValuation D)) =
        SubprobValuation.kleisliExtend (SubprobValuation.join D) := by
      rw [SubprobValuation.join_def, SubprobValuation.join_def,
        SubprobValuation.kleisliExtend_comp]
      rfl
    exact DFunLike.congr_fun (h1.trans h2.symm) Ξ
  left_unit D := DcpoCat.hom_ext fun ν ↦ by
    change SubprobValuation.join D (SubprobValuation.dirac (Topology.WithScott.toScott ν)) = ν
    rw [SubprobValuation.join_def]
    exact SubprobValuation.kleisliExtend_dirac (ScottContinuousHom.id (DcpoSubprobValuation D)) ν
  right_unit D := DcpoCat.hom_ext fun ν ↦ by
    change SubprobValuation.join D (SubprobValuation.map (SubprobValuation.diracHom D) ν) = ν
    have h := (SubprobValuation.kleisliExtend_eq_join_comp_map (SubprobValuation.diracHom D)).symm
    rw [SubprobValuation.kleisliExtend_unit] at h
    exact DFunLike.congr_fun h ν

end Order
