module

public import PaperLib.Geometry.SymplecticFloer.SpectralInvariant.Quasimorphism
public import PaperLib.GroupTheory.BoundedCohomology.PartialQuasimorphism
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric

import PaperLib.GroupTheory.BoundedCohomology.Brooks

/-!
# Quasimorphism Word-Length Bounds, Fragmentation Unboundedness, and Central Descent

Quantitative lower bounds on monoid subset word lengths, symmetric group word lengths, and
fragmentation norms via quasimorphisms and homogeneous quasimorphisms; unboundedness criteria
derived from vanishing homogeneous quasimorphisms; and descent of Entov–Polterovich spectral
homogenization across central torsion-kernel extensions, together with `[Nontrivial]` witnesses.

## Main declarations

- `Group.IsQuasimorphismWith.abs_map_le_of_isWordOver`,
  `Group.IsHomogeneousQuasimorphism.abs_map_le_mul_setWordLength`,
  `Group.IsHomogeneousQuasimorphism.abs_map_le_mul_setWordLength_of_vanish`,
  `Group.IsHomogeneousQuasimorphism.abs_map_le_mul_wordLength`,
  `Group.IsHomogeneousQuasimorphism.abs_map_le_mul_wordLength_of_vanish`,
  `Group.IsHomogeneousQuasimorphism.abs_map_le_mul_fragmentationNorm`,
  `Group.IsHomogeneousQuasimorphism.abs_map_le_mul_fragmentationNorm_of_vanish`.
- `Group.exists_lt_setWordLength_of_exists_hqm_vanish`,
  `Group.not_bddAbove_setWordLength_of_exists_hqm_vanish`,
  `Group.exists_lt_fragmentationNorm_of_exists_hqm_vanish`,
  `Group.not_bddAbove_fragmentationNorm_of_exists_hqm_vanish`,
  `Group.exists_nontrivial_fragmentationNorm_unbounded_witness`.
- `TauCeti.Floer.spectralHomogenization_eq_zero_of_isOfFinOrder`,
  `TauCeti.Floer.spectralHomogenization_mul_eq_left_of_commute_of_isOfFinOrder`,
  `TauCeti.Floer.spectralHomogenization_eq_of_map_eq_of_ker_torsion_central`,
  `TauCeti.Floer.descendedSpectralHomogenization`,
  `TauCeti.Floer.descendedSpectralHomogenization_def`,
  `TauCeti.Floer.descendedSpectralHomogenization_comp`,
  `TauCeti.Floer.descendedSpectralHomogenization_comp_of_finite`,
  `TauCeti.Floer.descendedSpectralHomogenization_isHomogeneousQuasimorphism_of_torsion_central`,
  `TauCeti.Floer.descendedSpectralHomogenization_isHomogeneousQuasimorphism`,
  `TauCeti.Floer.abs_sub_spectralHomogenization_le`,
  `TauCeti.Floer.abs_sub_descendedSpectralHomogenization_le`,
  `TauCeti.Floer.exists_nontrivial_central_descent_witness`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology commutatorElement

namespace Group

section WordAndFragmentationBounds

variable {G : Type*} [Group G]

omit [Group G] in
private lemma abs_sum_map_le_length_mul {f : G → ℝ} {S : Set G} {K : ℝ} (hS : ∀ s ∈ S, |f s| ≤ K)
    {w : List G} (hw : ∀ a ∈ w, a ∈ S) :
    |(w.map f).sum| ≤ (w.length : ℝ) * K := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : |f a| ≤ K := hS a (hw a List.mem_cons_self)
    have ht : |(t.map f).sum| ≤ (t.length : ℝ) * K :=
      ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    calc |f a + (t.map f).sum|
        ≤ |f a| + |(t.map f).sum| := abs_add_le _ _
      _ ≤ K + (t.length : ℝ) * K := add_le_add ha ht
      _ = ((t.length : ℝ) + 1) * K := by ring

/-- A `D`-quasimorphism `f` bounded by `K` on `S` satisfies `|f g| ≤ w.length * (K + D) + D` for
every word `w` over `S` representing `g`. -/
theorem IsQuasimorphismWith.abs_map_le_of_isWordOver {D K : ℝ} {f : G → ℝ} {S : Set G}
    {w : List G} {g : G} (hf : IsQuasimorphismWith D f) (hw : Monoid.IsWordOver S w g)
    (hS : ∀ s ∈ S, |f s| ≤ K) :
    |f g| ≤ (w.length : ℝ) * (K + D) + D := by
  by_cases hnil : w = []
  · subst hnil
    have hg1 : g = 1 := hw.2.symm
    rw [hg1, List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    exact hf.abs_map_one_le
  · have hprod := hw.2 ▸ hf.abs_map_list_prod_sub_sum_le hnil
    have hsum := abs_sum_map_le_length_mul hS hw.1
    have hlen : 1 ≤ w.length := List.length_pos_iff.mpr hnil
    have hsub : ((w.length - 1 : ℕ) : ℝ) = (w.length : ℝ) - 1 := by
      rw [Nat.cast_sub hlen, Nat.cast_one]
    rw [hsub] at hprod
    have htri : |f g| ≤ |f g - (w.map f).sum| + |(w.map f).sum| := by
      simpa [sub_add_cancel] using abs_add_le (f g - (w.map f).sum) (w.map f).sum
    linarith [hf.1]

/-- A homogeneous quasimorphism `f` bounded by `K` on `S` satisfies
`|f g| ≤ setWordLength S g * (K + quasimorphismDefect f)` for every `g ∈ Submonoid.closure S`. -/
theorem IsHomogeneousQuasimorphism.abs_map_le_mul_setWordLength {K : ℝ} {f : G → ℝ}
    {S : Set G} {g : G} (hf : IsHomogeneousQuasimorphism f) (hg : g ∈ Submonoid.closure S)
    (hS : ∀ s ∈ S, |f s| ≤ K) :
    |f g| ≤ (Monoid.setWordLength S g : ℝ) * (K + quasimorphismDefect f) := by
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg
  by_cases hnil : w = []
  · subst hnil
    have hg1 : g = 1 := hw.2.symm
    rw [← hlen, List.length_nil, Nat.cast_zero, zero_mul, hg1, hf.2.map_one, abs_zero]
  · have hprod :=
      hw.2 ▸ hf.1.isQuasimorphismWith_quasimorphismDefect.abs_map_list_prod_sub_sum_le hnil
    have hsum := abs_sum_map_le_length_mul hS hw.1
    have hsub : ((w.length - 1 : ℕ) : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast Nat.sub_le w.length 1
    have hdef : 0 ≤ quasimorphismDefect f := quasimorphismDefect_nonneg f
    have htri : |f g| ≤ |f g - (w.map f).sum| + |(w.map f).sum| := by
      simpa [sub_add_cancel] using abs_add_le (f g - (w.map f).sum) (w.map f).sum
    rw [← hlen]
    calc |f g|
        ≤ (w.length - 1 : ℕ) * quasimorphismDefect f + (w.length : ℝ) * K :=
          htri.trans (add_le_add hprod hsum)
      _ ≤ (w.length : ℝ) * quasimorphismDefect f + (w.length : ℝ) * K :=
          add_le_add (mul_le_mul_of_nonneg_right hsub hdef) le_rfl
      _ = (w.length : ℝ) * (K + quasimorphismDefect f) := by ring

/-- A homogeneous quasimorphism `f` vanishing on `S` satisfies
`|f g| ≤ setWordLength S g * quasimorphismDefect f` for every `g ∈ Submonoid.closure S`. -/
theorem IsHomogeneousQuasimorphism.abs_map_le_mul_setWordLength_of_vanish {f : G → ℝ}
    {S : Set G} {g : G} (hf : IsHomogeneousQuasimorphism f) (hg : g ∈ Submonoid.closure S)
    (hS : ∀ s ∈ S, f s = 0) :
    |f g| ≤ (Monoid.setWordLength S g : ℝ) * quasimorphismDefect f :=
  (hf.abs_map_le_mul_setWordLength (K := 0) hg fun s hs ↦ by simp [hS s hs]).trans_eq
    (by rw [zero_add])

/-- A homogeneous quasimorphism `f` bounded by `K ≥ 0` on `S` satisfies
`|f g| ≤ wordLength S g * (K + quasimorphismDefect f)` for every `g ∈ Subgroup.closure S`. -/
theorem IsHomogeneousQuasimorphism.abs_map_le_mul_wordLength {K : ℝ} {f : G → ℝ}
    {S : Set G} {g : G} (hf : IsHomogeneousQuasimorphism f) (hg : g ∈ Subgroup.closure S)
    (hK : 0 ≤ K) (hS : ∀ s ∈ S, |f s| ≤ K) :
    |f g| ≤ (Group.wordLength S g : ℝ) * (K + quasimorphismDefect f) := by
  have hg' : g ∈ Submonoid.closure (symmUnit S) := by
    rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
  refine (hf.abs_map_le_mul_setWordLength hg' fun a ha ↦ ?_).trans_eq (by rw [wordLength_def])
  rcases mem_symmUnit_iff.mp ha with haS | hainv | rfl
  · exact hS a haS
  · rw [← abs_neg, ← hf.2.map_inv]
    exact hS a⁻¹ hainv
  · simp [hf.2.map_one, hK]

/-- A homogeneous quasimorphism `f` vanishing on `S` satisfies
`|f g| ≤ wordLength S g * quasimorphismDefect f` for every `g ∈ Subgroup.closure S`. -/
theorem IsHomogeneousQuasimorphism.abs_map_le_mul_wordLength_of_vanish {f : G → ℝ}
    {S : Set G} {g : G} (hf : IsHomogeneousQuasimorphism f) (hg : g ∈ Subgroup.closure S)
    (hS : ∀ s ∈ S, f s = 0) :
    |f g| ≤ (Group.wordLength S g : ℝ) * quasimorphismDefect f :=
  (hf.abs_map_le_mul_wordLength (K := 0) hg le_rfl fun s hs ↦ by simp [hS s hs]).trans_eq
    (by rw [zero_add])

/-- A homogeneous quasimorphism `f` bounded by `K` on a subgroup `H` satisfies
`|f g| ≤ fragmentationNorm H g * (K + quasimorphismDefect f)` for every
`g ∈ Subgroup.normalClosure (H : Set G)`. -/
theorem IsHomogeneousQuasimorphism.abs_map_le_mul_fragmentationNorm {K : ℝ} {f : G → ℝ}
    {H : Subgroup G} {g : G} (hf : IsHomogeneousQuasimorphism f)
    (hg : g ∈ Subgroup.normalClosure (H : Set G)) (hH : ∀ h ∈ H, |f h| ≤ K) :
    |f g| ≤ Group.fragmentationNorm H g * (K + quasimorphismDefect f) := by
  have hlt : fragmentationENorm H g < ⊤ := fragmentationENorm_lt_top_iff.mpr hg
  obtain ⟨L, hlen, hprod⟩ := isFragmentationProd_toNat_fragmentationENorm hlt
  let w : List G := L.map fun p ↦ p.1 * (p.2 : G) * p.1⁻¹
  by_cases hnil : w = []
  · have hg1 : g = 1 := by simpa [w, hnil] using hprod.symm
    rw [hg1, hf.2.map_one, abs_zero, fragmentationNorm_one, zero_mul]
  · have hqm := hf.1.isQuasimorphismWith_quasimorphismDefect.abs_map_list_prod_sub_sum_le hnil
    rw [hprod] at hqm
    have hsum : |(w.map f).sum| ≤ (w.length : ℝ) * K :=
      abs_sum_map_le_length_mul (S := {x : G | |f x| ≤ K}) (fun _ hx ↦ hx) fun x hx ↦ by
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
        change |f (p.1 * (p.2 : G) * p.1⁻¹)| ≤ K
        rw [hf.map_conj]
        exact hH p.2 p.2.2
    have hsub : ((w.length - 1 : ℕ) : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast Nat.sub_le w.length 1
    have hdef : 0 ≤ quasimorphismDefect f := quasimorphismDefect_nonneg f
    have htri : |f g| ≤ |f g - (w.map f).sum| + |(w.map f).sum| := by
      simpa [sub_add_cancel] using abs_add_le (f g - (w.map f).sum) (w.map f).sum
    have hwlen : (w.length : ℝ) = Group.fragmentationNorm H g := by
      simp [w, hlen, fragmentationNorm_def]
    rw [← hwlen]
    calc |f g|
        ≤ (w.length - 1 : ℕ) * quasimorphismDefect f + (w.length : ℝ) * K :=
          htri.trans (add_le_add hqm hsum)
      _ ≤ (w.length : ℝ) * quasimorphismDefect f + (w.length : ℝ) * K :=
          add_le_add (mul_le_mul_of_nonneg_right hsub hdef) le_rfl
      _ = (w.length : ℝ) * (K + quasimorphismDefect f) := by ring

/-- A homogeneous quasimorphism `f` vanishing on a subgroup `H` satisfies
`|f g| ≤ fragmentationNorm H g * quasimorphismDefect f` for every
`g ∈ Subgroup.normalClosure (H : Set G)`. -/
theorem IsHomogeneousQuasimorphism.abs_map_le_mul_fragmentationNorm_of_vanish {f : G → ℝ}
    {H : Subgroup G} {g : G} (hf : IsHomogeneousQuasimorphism f)
    (hg : g ∈ Subgroup.normalClosure (H : Set G)) (hH : ∀ h ∈ H, f h = 0) :
    |f g| ≤ Group.fragmentationNorm H g * quasimorphismDefect f :=
  (hf.abs_map_le_mul_fragmentationNorm (K := 0) hg fun h hh ↦ by simp [hH h hh]).trans_eq
    (by rw [zero_add])

/-- If there exists a homogeneous quasimorphism vanishing on `S` and nonzero at some element of
`Submonoid.closure S`, then `Monoid.setWordLength S` takes arbitrarily large values on
`Submonoid.closure S`. -/
theorem exists_lt_setWordLength_of_exists_hqm_vanish {S : Set G}
    (hex : ∃ f : G → ℝ, IsHomogeneousQuasimorphism f ∧ (∀ s ∈ S, f s = 0) ∧
      ∃ g ∈ Submonoid.closure S, f g ≠ 0)
    (N : ℕ) :
    ∃ g ∈ Submonoid.closure S, N < Monoid.setWordLength S g := by
  obtain ⟨f, hf, hS, g, hg, hfg⟩ := hex
  have hpos_fg : 0 < |f g| := abs_pos.mpr hfg
  have hbase := hf.abs_map_le_mul_setWordLength_of_vanish hg hS
  have hpos_def : 0 < quasimorphismDefect f := by
    by_contra! hle
    have h0 : quasimorphismDefect f = 0 := le_antisymm hle (quasimorphismDefect_nonneg f)
    rw [h0, mul_zero] at hbase
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((N : ℝ) * quasimorphismDefect f / |f g|)
  refine ⟨g ^ n, (Submonoid.closure S).pow_mem hg n, ?_⟩
  have hpow := hf.abs_map_le_mul_setWordLength_of_vanish ((Submonoid.closure S).pow_mem hg n) hS
  rw [hf.2.map_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hpow
  have hlt : (N : ℝ) * quasimorphismDefect f < (n : ℝ) * |f g| :=
    (div_lt_iff₀ hpos_fg).mp hn
  have hreal : (N : ℝ) < (Monoid.setWordLength S (g ^ n) : ℝ) := by
    by_contra! hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos_def.le
    linarith
  exact_mod_cast hreal

/-- If there exists a homogeneous quasimorphism vanishing on `S` and nonzero at some element of
`Submonoid.closure S`, then `Monoid.setWordLength S` is unbounded above. -/
theorem not_bddAbove_setWordLength_of_exists_hqm_vanish {S : Set G}
    (hex : ∃ f : G → ℝ, IsHomogeneousQuasimorphism f ∧ (∀ s ∈ S, f s = 0) ∧
      ∃ g ∈ Submonoid.closure S, f g ≠ 0) :
    ¬ BddAbove (Set.range (Monoid.setWordLength S)) := by
  rw [not_bddAbove_iff]
  intro N
  obtain ⟨g, _, hgt⟩ := exists_lt_setWordLength_of_exists_hqm_vanish hex N
  exact ⟨Monoid.setWordLength S g, ⟨g, rfl⟩, hgt⟩

/-- If there exists a homogeneous quasimorphism vanishing on `H` and nonzero at some element of
`Subgroup.normalClosure (H : Set G)`, then `Group.fragmentationNorm H` takes arbitrarily large
values on `Subgroup.normalClosure (H : Set G)`. -/
theorem exists_lt_fragmentationNorm_of_exists_hqm_vanish {H : Subgroup G}
    (hex : ∃ f : G → ℝ, IsHomogeneousQuasimorphism f ∧ (∀ h ∈ H, f h = 0) ∧
      ∃ g ∈ Subgroup.normalClosure (H : Set G), f g ≠ 0)
    (R : ℝ) :
    ∃ g ∈ Subgroup.normalClosure (H : Set G), R < Group.fragmentationNorm H g := by
  obtain ⟨f, hf, hH, g, hg, hfg⟩ := hex
  have hpos_fg : 0 < |f g| := abs_pos.mpr hfg
  have hbase := hf.abs_map_le_mul_fragmentationNorm_of_vanish hg hH
  have hpos_def : 0 < quasimorphismDefect f := by
    by_contra! hle
    have h0 : quasimorphismDefect f = 0 := le_antisymm hle (quasimorphismDefect_nonneg f)
    rw [h0, mul_zero] at hbase
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (R * quasimorphismDefect f / |f g|)
  refine ⟨g ^ n, Subgroup.pow_mem _ hg n, ?_⟩
  have hpow := hf.abs_map_le_mul_fragmentationNorm_of_vanish (Subgroup.pow_mem _ hg n) hH
  rw [hf.2.map_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hpow
  have hlt : R * quasimorphismDefect f < (n : ℝ) * |f g| :=
    (div_lt_iff₀ hpos_fg).mp hn
  by_contra! hle
  have hmul := mul_le_mul_of_nonneg_right hle hpos_def.le
  linarith

/-- If there exists a homogeneous quasimorphism vanishing on `H` and nonzero at some element of
`Subgroup.normalClosure (H : Set G)`, then `Group.fragmentationNorm H` is unbounded above. -/
theorem not_bddAbove_fragmentationNorm_of_exists_hqm_vanish {H : Subgroup G}
    (hex : ∃ f : G → ℝ, IsHomogeneousQuasimorphism f ∧ (∀ h ∈ H, f h = 0) ∧
      ∃ g ∈ Subgroup.normalClosure (H : Set G), f g ≠ 0) :
    ¬ BddAbove (Set.range (Group.fragmentationNorm H)) := by
  rw [not_bddAbove_iff]
  intro R
  obtain ⟨g, _, hgt⟩ := exists_lt_fragmentationNorm_of_exists_hqm_vanish hex R
  exact ⟨Group.fragmentationNorm H g, ⟨g, rfl⟩, hgt⟩

end WordAndFragmentationBounds

section FragmentationWitness

/-- Concrete `[Nontrivial]` witness on `FreeGroup (Fin 2)`: for `H = ⟨FreeGroup.of 0⟩`, the
homogenized Brooks quasimorphism `homogenizeQuasimorphism (FreeGroup.brooksPair 0 1)` vanishes on
`H` and equals `1` on `[of 0, of 1] ∈ normalClosure H`, proving unboundedness of
`Group.fragmentationNorm H`, while `Group.fragmentationNorm ⊤` is bounded above by `1`. -/
theorem exists_nontrivial_fragmentationNorm_unbounded_witness :
    Nontrivial (FreeGroup (Fin 2)) ∧
      (∃ f : FreeGroup (Fin 2) → ℝ, IsHomogeneousQuasimorphism f ∧
        (∀ h ∈ Subgroup.closure {FreeGroup.of (0 : Fin 2)}, f h = 0) ∧
        ∃ g ∈ Subgroup.normalClosure
          (Subgroup.closure {FreeGroup.of (0 : Fin 2)} : Set (FreeGroup (Fin 2))), f g ≠ 0) ∧
      ¬ BddAbove (Set.range (Group.fragmentationNorm
        (Subgroup.closure {FreeGroup.of (0 : Fin 2)} : Subgroup (FreeGroup (Fin 2))))) ∧
      BddAbove (Set.range (Group.fragmentationNorm (⊤ : Subgroup (FreeGroup (Fin 2))))) := by
  let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.closure {FreeGroup.of (0 : Fin 2)}
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  have hab : (0 : Fin 2) ≠ 1 := by decide
  have hnt : Nontrivial (FreeGroup (Fin 2)) := ⟨⟨a, 1, fun h ↦ by
    have hw := congrArg FreeGroup.toWord h
    simp [a] at hw⟩⟩
  let f : FreeGroup (Fin 2) → ℝ := Group.homogenizeQuasimorphism (FreeGroup.brooksPair 0 1)
  have hf : IsHomogeneousQuasimorphism f :=
    (FreeGroup.isQuasimorphism_brooksPair 0 1).isHomogeneousQuasimorphism_homogenizeQuasimorphism
  have hH : ∀ h ∈ H, f h = 0 := fun h hh ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp hh
    change f (a ^ k) = 0
    rw [hf.2 a k]
    dsimp only [f, a]
    rw [FreeGroup.homogenize_brooksPair_of_left hab, mul_zero]
  have hcomm_mem : ⁅a, b⁆ ∈ Subgroup.normalClosure (H : Set (FreeGroup (Fin 2))) := by
    have haH : a ∈ Subgroup.normalClosure (H : Set (FreeGroup (Fin 2))) :=
      Subgroup.subset_normalClosure (Subgroup.subset_closure rfl)
    have hconj : b * a⁻¹ * b⁻¹ ∈ Subgroup.normalClosure (H : Set (FreeGroup (Fin 2))) :=
      (Subgroup.normalClosure_normal (s := (H : Set (FreeGroup (Fin 2))))).conj_mem _
        (inv_mem haH) b
    have hmul : a * (b * a⁻¹ * b⁻¹) = ⁅a, b⁆ := by rw [commutatorElement_def]; group
    exact hmul ▸ mul_mem haH hconj
  have hne : f ⁅a, b⁆ ≠ 0 := by
    rw [show f ⁅a, b⁆ = 1 from FreeGroup.homogenize_brooksPair_commutator hab]
    norm_num
  have hex : ∃ f : FreeGroup (Fin 2) → ℝ, IsHomogeneousQuasimorphism f ∧
      (∀ h ∈ H, f h = 0) ∧
      ∃ g ∈ Subgroup.normalClosure (H : Set (FreeGroup (Fin 2))), f g ≠ 0 :=
    ⟨f, hf, hH, ⁅a, b⁆, hcomm_mem, hne⟩
  have hbdd_top :
      BddAbove (Set.range (Group.fragmentationNorm (⊤ : Subgroup (FreeGroup (Fin 2))))) :=
    ⟨1, by
      rintro _ ⟨g, rfl⟩
      rw [fragmentationNorm_top_eq_trivialConjInvariantNorm]
      by_cases hg : g = 1
      · simp [hg]
      · simp [trivialConjInvariantNorm_of_ne_one hg]⟩
  exact ⟨hnt, hex, not_bddAbove_fragmentationNorm_of_exists_hqm_vanish hex, hbdd_top⟩

end FragmentationWitness

end Group

namespace TauCeti.Floer

section CentralDescent

/-- Spectral homogenization of any subadditive functional vanishes on finite-order elements. -/
theorem spectralHomogenization_eq_zero_of_isOfFinOrder {G : Type*} [Group G] {σ : G → ℝ}
    (hsub : ∀ g h : G, σ (g * h) ≤ σ g + σ h) {g : G} (hg : IsOfFinOrder g) :
    spectralHomogenization σ g = 0 := by
  obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have hpow := spectralHomogenization_pow hsub g m
  rw [hgm, spectralHomogenization_one hsub] at hpow
  exact (mul_eq_zero.mp hpow.symm).resolve_left (by positivity)

/-- Multiplying by a commuting finite-order element does not change `spectralHomogenization`. -/
theorem spectralHomogenization_mul_eq_left_of_commute_of_isOfFinOrder {G : Type*} [Group G]
    {σ : G → ℝ} (hsub : ∀ x y : G, σ (x * y) ≤ σ x + σ y) {g z : G} (hcomm : Commute g z)
    (hz : IsOfFinOrder z) :
    spectralHomogenization σ (g * z) = spectralHomogenization σ g := by
  have hz0 : spectralHomogenization σ z = 0 :=
    spectralHomogenization_eq_zero_of_isOfFinOrder hsub hz
  have hzinv0 : spectralHomogenization σ z⁻¹ = 0 :=
    spectralHomogenization_eq_zero_of_isOfFinOrder hsub hz.inv
  have hle := hcomm.spectralHomogenization_mul_le hsub
  rw [hz0, add_zero] at hle
  have hcomm_inv : Commute (g * z) z⁻¹ := (hcomm.mul_left rfl).inv_right
  have hge := hcomm_inv.spectralHomogenization_mul_le hsub
  rw [mul_inv_cancel_right, hzinv0, add_zero] at hge
  exact le_antisymm hle hge

/-- For a homomorphism `π : E →* G` with central torsion kernel, `spectralHomogenization σ` is
constant on fibers of `π`. -/
theorem spectralHomogenization_eq_of_map_eq_of_ker_torsion_central {E G : Type*} [Group E]
    [Group G] {π : E →* G} {σ : E → ℝ} (hsub : ∀ x y : E, σ (x * y) ≤ σ x + σ y)
    (hker_tor : ∀ z ∈ π.ker, IsOfFinOrder z) (hker_cen : π.ker ≤ Subgroup.center E)
    {x y : E} (hxy : π x = π y) :
    spectralHomogenization σ x = spectralHomogenization σ y := by
  have hz_ker : x⁻¹ * y ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
  have hcomm : Commute x (x⁻¹ * y) := Subgroup.mem_center_iff.mp (hker_cen hz_ker) x
  have heq := spectralHomogenization_mul_eq_left_of_commute_of_isOfFinOrder hsub hcomm
    (hker_tor _ hz_ker)
  rw [mul_inv_cancel_left] at heq
  exact heq.symm

/-- Descended spectral homogenization along a surjective homomorphism `π : E →* G`, defined by
evaluating `spectralHomogenization σ` on a section `Function.surjInv hsurj`. -/
noncomputable def descendedSpectralHomogenization {E G : Type*} [Monoid E] [Monoid G] (π : E →* G)
    (hsurj : Function.Surjective π) (σ : E → ℝ) (g : G) : ℝ :=
  spectralHomogenization σ (Function.surjInv hsurj g)

/-- Definitional unfolding of `descendedSpectralHomogenization`. -/
theorem descendedSpectralHomogenization_def {E G : Type*} [Monoid E] [Monoid G] (π : E →* G)
    (hsurj : Function.Surjective π) (σ : E → ℝ) (g : G) :
    descendedSpectralHomogenization π hsurj σ g =
      spectralHomogenization σ (Function.surjInv hsurj g) :=
  rfl

/-- Under a central torsion kernel, `descendedSpectralHomogenization π hsurj σ (π x)` recovers
`spectralHomogenization σ x`. -/
@[simp]
theorem descendedSpectralHomogenization_comp {E G : Type*} [Group E] [Group G]
    {π : E →* G} (hsurj : Function.Surjective π) {σ : E → ℝ}
    (hsub : ∀ x y : E, σ (x * y) ≤ σ x + σ y)
    (hker_tor : ∀ z ∈ π.ker, IsOfFinOrder z) (hker_cen : π.ker ≤ Subgroup.center E) (x : E) :
    descendedSpectralHomogenization π hsurj σ (π x) = spectralHomogenization σ x :=
  spectralHomogenization_eq_of_map_eq_of_ker_torsion_central hsub hker_tor hker_cen
    (Function.surjInv_eq hsurj (π x))

private lemma ker_torsion_of_finite {E G : Type*} [Group E] [Group G] (π : E →* G)
    [Finite π.ker] : ∀ z ∈ π.ker, IsOfFinOrder z := fun z hz ↦ by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨z, hz⟩ : π.ker))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using congrArg Subtype.val hpow⟩

/-- Convenience specialization of `descendedSpectralHomogenization_comp` when `π.ker` is finite. -/
@[simp]
theorem descendedSpectralHomogenization_comp_of_finite {E G : Type*} [Group E] [Group G]
    {π : E →* G} (hsurj : Function.Surjective π) [Finite π.ker] {σ : E → ℝ}
    (hsub : ∀ x y : E, σ (x * y) ≤ σ x + σ y) (hker_cen : π.ker ≤ Subgroup.center E)
    (x : E) :
    descendedSpectralHomogenization π hsurj σ (π x) = spectralHomogenization σ x :=
  descendedSpectralHomogenization_comp hsurj hsub (ker_torsion_of_finite π) hker_cen x

/-- Descent of subadditive bounded-asymmetry functionals across a central torsion-kernel extension
produces a homogeneous quasimorphism with defect at most `2 * D`. -/
theorem descendedSpectralHomogenization_isHomogeneousQuasimorphism_of_torsion_central
    {E G : Type*} [Group E] [Group G] {π : E →* G} (hsurj : Function.Surjective π)
    {σ : E → ℝ} {D : ℝ} (hsub : ∀ x y : E, σ (x * y) ≤ σ x + σ y)
    (hbdd : ∀ x : E, σ x + σ x⁻¹ ≤ D)
    (hker_tor : ∀ z ∈ π.ker, IsOfFinOrder z) (hker_cen : π.ker ≤ Subgroup.center E) :
    Group.IsHomogeneousQuasimorphism (descendedSpectralHomogenization π hsurj σ) ∧
      Group.quasimorphismDefect (descendedSpectralHomogenization π hsurj σ) ≤ 2 * D := by
  have hD0 : 0 ≤ D := nonneg_of_add_inv_le hsub hbdd
  have hcomp := fun x ↦ descendedSpectralHomogenization_comp hsurj hsub hker_tor hker_cen x
  have hqm : Group.IsQuasimorphism (descendedSpectralHomogenization π hsurj σ) := by
    refine ⟨2 * D, by positivity, fun g h ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj g
    obtain ⟨y, rfl⟩ := hsurj h
    rw [← map_mul, hcomp, hcomp, hcomp]
    exact abs_spectralHomogenization_mul_sub_le hsub hbdd x y
  refine ⟨⟨hqm, fun g k ↦ ?_⟩, (hqm.quasimorphismDefect_le_iff (by positivity)).mpr ⟨by positivity,
    fun g h ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hsurj g
    rw [← map_zpow, hcomp, hcomp, spectralHomogenization_zpow hsub hbdd]
  · obtain ⟨x, rfl⟩ := hsurj g
    obtain ⟨y, rfl⟩ := hsurj h
    rw [← map_mul, hcomp, hcomp, hcomp]
    exact abs_spectralHomogenization_mul_sub_le hsub hbdd x y

/-- Finite-kernel convenience version of
`descendedSpectralHomogenization_isHomogeneousQuasimorphism_of_torsion_central`. -/
theorem descendedSpectralHomogenization_isHomogeneousQuasimorphism
    {E G : Type*} [Group E] [Group G] {π : E →* G} (hsurj : Function.Surjective π)
    [Finite π.ker] {σ : E → ℝ} {D : ℝ} (hsub : ∀ x y : E, σ (x * y) ≤ σ x + σ y)
    (hbdd : ∀ x : E, σ x + σ x⁻¹ ≤ D) (hker_cen : π.ker ≤ Subgroup.center E) :
    Group.IsHomogeneousQuasimorphism (descendedSpectralHomogenization π hsurj σ) ∧
      Group.quasimorphismDefect (descendedSpectralHomogenization π hsurj σ) ≤ 2 * D :=
  descendedSpectralHomogenization_isHomogeneousQuasimorphism_of_torsion_central
    hsurj hsub hbdd (ker_torsion_of_finite π) hker_cen

private lemma apply_pow_mul_inv_pow_le {G : Type*} [Group G] {ν : G → ℝ}
    (hsub : ∀ x y : G, ν (x * y) ≤ ν x + ν y) (hconj : ∀ a b : G, ν (a * b * a⁻¹) = ν b)
    (x y : G) : ∀ {k : ℕ}, 1 ≤ k → ν (x ^ k * (y ^ k)⁻¹) ≤ (k : ℝ) * ν (x * y⁻¹)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := apply_pow_mul_inv_pow_le hsub hconj x y (k := k + 1) (by omega)
    have hsplit : x ^ (k + 2) * (y ^ (k + 2))⁻¹ =
        (x ^ (k + 1) * (x * y⁻¹) * (x ^ (k + 1))⁻¹) * (x ^ (k + 1) * (y ^ (k + 1))⁻¹) := by
      rw [pow_succ x (k + 1), pow_succ y (k + 1), mul_inv_rev]
      group
    rw [hsplit, show (k + 2 : ℕ) = (k + 1) + 1 from rfl, Nat.cast_add, Nat.cast_one, add_one_mul]
    calc ν ((x ^ (k + 1) * (x * y⁻¹) * (x ^ (k + 1))⁻¹) * (x ^ (k + 1) * (y ^ (k + 1))⁻¹))
        ≤ ν (x ^ (k + 1) * (x * y⁻¹) * (x ^ (k + 1))⁻¹) + ν (x ^ (k + 1) * (y ^ (k + 1))⁻¹) :=
          hsub _ _
      _ = ν (x * y⁻¹) + ν (x ^ (k + 1) * (y ^ (k + 1))⁻¹) := by rw [hconj]
      _ ≤ ν (x * y⁻¹) + ((k + 1 : ℕ) : ℝ) * ν (x * y⁻¹) := add_le_add le_rfl ih
      _ = ((k + 1 : ℕ) : ℝ) * ν (x * y⁻¹) + ν (x * y⁻¹) := by ring

/-- Lipschitz inheritance under `spectralHomogenization` with respect to a subadditive,
conjugation-invariant functional `ν`. -/
theorem abs_sub_spectralHomogenization_le {G : Type*} [Group G] {σ ν : G → ℝ}
    (hsub_σ : ∀ x y : G, σ (x * y) ≤ σ x + σ y)
    (hsub_ν : ∀ x y : G, ν (x * y) ≤ ν x + ν y)
    (hconj_ν : ∀ a b : G, ν (a * b * a⁻¹) = ν b)
    (hlip : ∀ x y : G, |σ x - σ y| ≤ ν (x * y⁻¹)) (x y : G) :
    |spectralHomogenization σ x - spectralHomogenization σ y| ≤ ν (x * y⁻¹) := by
  refine le_of_tendsto
    ((tendsto_spectralHomogenization hsub_σ x).sub (tendsto_spectralHomogenization hsub_σ y)).abs
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have hk_pos : 0 < (k : ℝ) := by positivity
  rw [← sub_div, abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
  exact (hlip (x ^ k) (y ^ k)).trans
    ((apply_pow_mul_inv_pow_le hsub_ν hconj_ν x y hk).trans_eq (mul_comm _ _))

/-- Lipschitz inheritance for `descendedSpectralHomogenization` with respect to a subadditive,
conjugation-invariant functional `ν` on the quotient group `G`. -/
theorem abs_sub_descendedSpectralHomogenization_le {E G : Type*} [Group E] [Group G]
    {π : E →* G} (hsurj : Function.Surjective π) {σ : E → ℝ} {ν : G → ℝ}
    (hsub_σ : ∀ x y : E, σ (x * y) ≤ σ x + σ y)
    (hker_tor : ∀ z ∈ π.ker, IsOfFinOrder z) (hker_cen : π.ker ≤ Subgroup.center E)
    (hsub_ν : ∀ g h : G, ν (g * h) ≤ ν g + ν h)
    (hconj_ν : ∀ g h : G, ν (g * h * g⁻¹) = ν h)
    (hlip : ∀ x y : E, |σ x - σ y| ≤ ν (π (x * y⁻¹))) (g h : G) :
    |descendedSpectralHomogenization π hsurj σ g -
      descendedSpectralHomogenization π hsurj σ h| ≤ ν (g * h⁻¹) := by
  obtain ⟨x, rfl⟩ := hsurj g
  obtain ⟨y, rfl⟩ := hsurj h
  rw [descendedSpectralHomogenization_comp hsurj hsub_σ hker_tor hker_cen x,
    descendedSpectralHomogenization_comp hsurj hsub_σ hker_tor hker_cen y,
    ← map_inv, ← map_mul]
  exact abs_sub_spectralHomogenization_le (ν := fun z ↦ ν (π z)) hsub_σ
    (fun a b ↦ by simpa [map_mul] using hsub_ν (π a) (π b))
    (fun a b ↦ by simpa [map_mul, map_inv] using hconj_ν (π a) (π b))
    hlip x y

end CentralDescent

section DescentWitness

/-- Concrete `[Nontrivial]` witness for finite-kernel central descent: on
`Multiplicative ℤ × Multiplicative (ZMod 2)` projecting onto `Multiplicative ℤ` via `MonoidHom.fst`,
the kernel is nontrivial, finite, and central, and `descendedSpectralHomogenization` recovers
`Multiplicative.toAdd` as a nonzero homogeneous quasimorphism. Moreover, dropping the torsion
hypothesis on the kernel allows fiberwise variation (`Multiplicative ℤ × Multiplicative ℤ`). -/
theorem exists_nontrivial_central_descent_witness :
    let π := MonoidHom.fst (Multiplicative ℤ) (Multiplicative (ZMod 2))
    let σ : Multiplicative ℤ × Multiplicative (ZMod 2) → ℝ :=
      fun p ↦ shiftedIntSubadditive p.1 + (if p.2 = 1 then 0 else 1)
    Nontrivial (Multiplicative ℤ × Multiplicative (ZMod 2)) ∧
      Nontrivial (Multiplicative ℤ) ∧
      Nontrivial π.ker ∧
      Finite π.ker ∧
      π.ker ≤ Subgroup.center (Multiplicative ℤ × Multiplicative (ZMod 2)) ∧
      Group.IsHomogeneousQuasimorphism (descendedSpectralHomogenization π Prod.fst_surjective σ) ∧
      descendedSpectralHomogenization π Prod.fst_surjective σ =
        (fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ)) ∧
      descendedSpectralHomogenization π Prod.fst_surjective σ ≠ 0 ∧
      (∃ (π' : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ)
        (σ' : Multiplicative ℤ × Multiplicative ℤ → ℝ),
        (∀ x y, σ' (x * y) ≤ σ' x + σ' y) ∧
        π'.ker ≤ Subgroup.center (Multiplicative ℤ × Multiplicative ℤ) ∧
        ∃ x y, π' x = π' y ∧ spectralHomogenization σ' x ≠ spectralHomogenization σ' y) := by
  let π := MonoidHom.fst (Multiplicative ℤ) (Multiplicative (ZMod 2))
  let σ : Multiplicative ℤ × Multiplicative (ZMod 2) → ℝ :=
    fun p ↦ shiftedIntSubadditive p.1 + (if p.2 = 1 then 0 else 1)
  have hker_nt : Nontrivial π.ker := by
    refine ⟨⟨⟨(1, Multiplicative.ofAdd (1 : ZMod 2)), rfl⟩, 1, fun h ↦ ?_⟩⟩
    have h2 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective (congrArg (fun x ↦ x.1.2) h)
    exact one_ne_zero h2
  have hker_fin : Finite π.ker :=
    Finite.of_injective (fun x : π.ker ↦ x.1.2) fun x y hxy ↦
      Subtype.ext (Prod.ext (x.2.trans y.2.symm) hxy)
  have hker_cen : π.ker ≤ Subgroup.center (Multiplicative ℤ × Multiplicative (ZMod 2)) :=
    fun _ _ ↦ Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _
  have hsub : ∀ p q : Multiplicative ℤ × Multiplicative (ZMod 2), σ (p * q) ≤ σ p + σ q := by
    intro p q
    have h1 := (spectralHomogenization_shiftedIntSubadditive p.1).2.1 p.1 q.1
    have h2 : (if (p * q).2 = 1 then (0 : ℝ) else 1) ≤
        (if p.2 = 1 then 0 else 1) + (if q.2 = 1 then 0 else 1) := by
      simp only [Prod.snd_mul]
      by_cases hp : p.2 = 1 <;> by_cases hq : q.2 = 1 <;> simp [hp, hq]
      split_ifs <;> norm_num
    dsimp only [σ]
    rw [Prod.fst_mul]
    linarith
  have hbdd : ∀ p : Multiplicative ℤ × Multiplicative (ZMod 2), σ p + σ p⁻¹ ≤ 4 := by
    intro p
    have h1 := (spectralHomogenization_shiftedIntSubadditive p.1).2.2.1 p.1
    have h2 : (if p.2 = 1 then (0 : ℝ) else 1) + (if p⁻¹.2 = 1 then 0 else 1) ≤ 2 := by
      split_ifs <;> norm_num
    dsimp only [σ]
    rw [Prod.fst_inv]
    linarith
  have hspec : ∀ g : Multiplicative ℤ,
      descendedSpectralHomogenization π Prod.fst_surjective σ g =
        ((Multiplicative.toAdd g : ℤ) : ℝ) := fun g ↦ by
    have hg : π (g, 1) = g := rfl
    conv_lhs => rw [← hg]
    rw [descendedSpectralHomogenization_comp_of_finite Prod.fst_surjective hsub hker_cen (g, 1)]
    have hcomp :
        spectralHomogenization σ (g, 1) = spectralHomogenization shiftedIntSubadditive g := by
      rw [spectralHomogenization_def, spectralHomogenization_def]
      congr 1
      ext r
      simp [σ]
    rw [hcomp, (spectralHomogenization_shiftedIntSubadditive g).2.2.2]
  have hdesc := descendedSpectralHomogenization_isHomogeneousQuasimorphism
    Prod.fst_surjective hsub hbdd hker_cen
  have hne0 : descendedSpectralHomogenization π Prod.fst_surjective σ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (Multiplicative.ofAdd 1)
    rw [hspec] at h1
    simp at h1
  refine ⟨inferInstance, inferInstance, hker_nt, hker_fin, hker_cen, hdesc.1, funext hspec, hne0,
    MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ),
    fun p ↦ ((Multiplicative.toAdd p.2 : ℤ) : ℝ),
    fun p q ↦ by simp, fun _ _ ↦ Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _,
    (1, 1), (1, Multiplicative.ofAdd 1), rfl, ?_⟩
  have h0 : spectralHomogenization (fun p : Multiplicative ℤ × Multiplicative ℤ ↦
      ((Multiplicative.toAdd p.2 : ℤ) : ℝ)) (1, 1) = 0 :=
    spectralHomogenization_one (fun _ _ ↦ by simp)
  have h1 : spectralHomogenization (fun p : Multiplicative ℤ × Multiplicative ℤ ↦
      ((Multiplicative.toAdd p.2 : ℤ) : ℝ)) (1, Multiplicative.ofAdd 1) = 1 := by
    have hconst : range (fun k : ℕ+ ↦ ((Multiplicative.toAdd
        (((1, Multiplicative.ofAdd 1) : Multiplicative ℤ × Multiplicative ℤ) ^ (k : ℕ)).2 :
        ℤ) : ℝ) / (k : ℝ)) = {1} := by
      ext r
      simp only [Prod.pow_snd, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, Int.cast_natCast,
        mem_range, mem_singleton_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hr ↦ ⟨1, by simp [hr]⟩⟩
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      rwa [div_self hk0, eq_comm] at hk
    rw [spectralHomogenization_def, hconst, csInf_singleton]
  linarith

end DescentWitness

end TauCeti.Floer
