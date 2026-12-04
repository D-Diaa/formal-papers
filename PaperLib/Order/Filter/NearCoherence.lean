module

public import PaperLib.Order.Filter.RapidUltrafilter

/-!
# Near Coherence of Filters and Absence of $q$-Points

This module formalizes Blass's near-coherence equivalence relation on `Ultrafilter ℕ`, the
ZFC-independent absence of $q$-points hypothesis (`Ultrafilter.NoQPoints`), and the Blass–Shelah
Near Coherence of Filters principle (`Ultrafilter.NearCoherenceOfFilters`).

## Main declarations

- `Ultrafilter.AreNearlyCoherent`: near coherence of ultrafilters on `ℕ` via a common finite-to-one
  pushforward `f_* U = f_* V`, with monotone surjection characterization
  (`Ultrafilter.areNearlyCoherent_iff_exists_monotone_surjective`), equivalence-relation properties
  (`Ultrafilter.AreNearlyCoherent.refl`, `Ultrafilter.AreNearlyCoherent.symm`,
  `Ultrafilter.AreNearlyCoherent.trans`, `Ultrafilter.equivalence_areNearlyCoherent`), and
  Rudin–Keisler compatibility (`Ultrafilter.RudinKeislerEquiv.areNearlyCoherent`).
- `Ultrafilter.NoQPoints`, `Ultrafilter.NearCoherenceOfFilters`: canonical Layer 3 `Prop`
  predicates for the absence of $q$-points on `ℕ` and the Near Coherence of Filters principle,
  together with monotone-surjection equivalence, Rudin–Keisler rigidity of $q$-points under near
  coherence (`Ultrafilter.IsQPoint.rudinKeislerLe_of_areNearlyCoherent`,
  `Ultrafilter.IsQPoint.rudinKeislerEquiv_of_areNearlyCoherent`,
  `Ultrafilter.NearCoherenceOfFilters.rudinKeislerEquiv_of_isQPoint`,
  `Ultrafilter.IsQPoint.isSelective_of_areNearlyCoherent_isPPoint`), principal vs. nonprincipal
  separation (`Ultrafilter.areNearlyCoherent_pure`, `Ultrafilter.AreNearlyCoherent.isFree_iff`,
  `Ultrafilter.not_areNearlyCoherent_pure_of_isFree`, `Ultrafilter.not_forall_areNearlyCoherent`),
  and Continuum Hypothesis refutation (`Ultrafilter.not_noQPoints_of_continuum_eq_aleph_one`).
-/

@[expose] public section

open scoped Cardinal

namespace Ultrafilter

/-- Two ultrafilters $U, V$ on $\mathbb{N}$ are *nearly coherent* if they have equal pushforwards
along some finite-to-one map $f : \mathbb{N} \to \mathbb{N}$. -/
def AreNearlyCoherent (U V : Ultrafilter ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ y : ℕ, (f ⁻¹' {y}).Finite) ∧ Ultrafilter.map f U = Ultrafilter.map f V

/-- Definitional unfolding of `Ultrafilter.AreNearlyCoherent`. -/
lemma areNearlyCoherent_def (U V : Ultrafilter ℕ) :
    U.AreNearlyCoherent V =
      (∃ f : ℕ → ℕ, (∀ y : ℕ, (f ⁻¹' {y}).Finite) ∧ Ultrafilter.map f U = Ultrafilter.map f V) :=
  rfl

/-- Logical equivalence unfolding `Ultrafilter.AreNearlyCoherent`. -/
@[simp, grind =]
lemma areNearlyCoherent_iff {U V : Ultrafilter ℕ} :
    U.AreNearlyCoherent V ↔
      ∃ f : ℕ → ℕ, (∀ y : ℕ, (f ⁻¹' {y}).Finite) ∧ Ultrafilter.map f U = Ultrafilter.map f V :=
  Iff.rfl

/-- The ZFC-independent *absence of $q$-points* hypothesis asserting that no ultrafilter on
$\mathbb{N}$ is a $q$-point. -/
def NoQPoints : Prop := ¬ ∃ U : Ultrafilter ℕ, U.IsQPoint

/-- Definitional unfolding of `Ultrafilter.NoQPoints`. -/
lemma noQPoints_def : NoQPoints = ¬ ∃ U : Ultrafilter ℕ, U.IsQPoint := rfl

/-- Universal-quantifier characterization of `Ultrafilter.NoQPoints`. -/
@[simp, grind =]
lemma noQPoints_iff : NoQPoints ↔ ∀ U : Ultrafilter ℕ, ¬ U.IsQPoint := not_exists

/-- The Blass–Shelah *Near Coherence of Filters* ($\mathrm{NCF}$) principle asserting that any two
free ultrafilters on $\mathbb{N}$ are nearly coherent. -/
def NearCoherenceOfFilters : Prop :=
  ∀ U V : Ultrafilter ℕ, U.IsFree → V.IsFree → U.AreNearlyCoherent V

/-- Definitional unfolding of `Ultrafilter.NearCoherenceOfFilters`. -/
lemma nearCoherenceOfFilters_def :
    NearCoherenceOfFilters =
      ∀ U V : Ultrafilter ℕ, U.IsFree → V.IsFree → U.AreNearlyCoherent V := rfl

/-- Logical equivalence unfolding `Ultrafilter.NearCoherenceOfFilters`. -/
@[simp, grind =]
lemma nearCoherenceOfFilters_iff :
    NearCoherenceOfFilters ↔
      ∀ U V : Ultrafilter ℕ, U.IsFree → V.IsFree → U.AreNearlyCoherent V := Iff.rfl

/-- Every monotone surjective map $g : \mathbb{N} \to \mathbb{N}$ has finite fibers. -/
theorem finite_preimage_singleton_of_monotone_surjective {g : ℕ → ℕ} (hmono : Monotone g)
    (hsurj : Function.Surjective g) (y : ℕ) : (g ⁻¹' {y}).Finite := by
  obtain ⟨x₀, hx₀⟩ := hsurj (y + 1)
  refine (Set.finite_lt_nat x₀).subset fun x hx ↦ Set.mem_Iio.mpr (lt_of_not_ge fun hge ↦ ?_)
  have hle : y + 1 ≤ y := hx₀ ▸ (hx : g x = y) ▸ hmono hge
  omega

/-- Near coherence of ultrafilters on $\mathbb{N}$ is reflexive. -/
theorem AreNearlyCoherent.refl (U : Ultrafilter ℕ) : U.AreNearlyCoherent U :=
  ⟨id, fun y ↦ by simp, rfl⟩

/-- Near coherence of ultrafilters on $\mathbb{N}$ is symmetric. -/
@[symm]
theorem AreNearlyCoherent.symm {U V : Ultrafilter ℕ} (h : U.AreNearlyCoherent V) :
    V.AreNearlyCoherent U :=
  let ⟨f, hf, hEq⟩ := h; ⟨f, hf, hEq.symm⟩

/-- Symmetry equivalence for `Ultrafilter.AreNearlyCoherent`. -/
theorem areNearlyCoherent_comm {U V : Ultrafilter ℕ} :
    U.AreNearlyCoherent V ↔ V.AreNearlyCoherent U :=
  ⟨AreNearlyCoherent.symm, AreNearlyCoherent.symm⟩

private def modThreeCollapse (r z : ℕ) : ℕ :=
  if r = 0 then (z + 1) / 3 else if r = 1 then z / 3 else (z + 2) / 3

private lemma monotone_modThreeCollapse (r : ℕ) : Monotone (modThreeCollapse r) := by
  intro a b hab
  simp only [modThreeCollapse]
  split_ifs <;> omega

private lemma surjective_modThreeCollapse {r : ℕ} (hr : r < 3) :
    Function.Surjective (modThreeCollapse r) := by
  intro y
  rcases r with _ | _ | _ | r
  · exact ⟨3 * y, by simp [modThreeCollapse]; omega⟩
  · exact ⟨3 * y, by simp [modThreeCollapse]⟩
  · rcases y with _ | y
    · exact ⟨0, rfl⟩
    · exact ⟨3 * y + 1, by simp [modThreeCollapse]; omega⟩
  · omega

private lemma modThreeCollapse_eq_of_close {r m z : ℕ} (hr : r < 3) (hm : m % 3 = r)
    (hzm : z ≤ m + 1) (hmz : m ≤ z + 1) :
    modThreeCollapse r z = modThreeCollapse r m := by
  rcases r with _ | _ | _ | r
  · simp [modThreeCollapse]; omega
  · simp [modThreeCollapse]; omega
  · simp [modThreeCollapse]; omega
  · omega

private lemma exists_monotone_surjective_eq_on_rel {R : ℕ → ℕ → Prop}
    (hsym : ∀ ⦃x y : ℕ⦄, R x y → R y x)
    (hfin : ∀ x : ℕ, {y : ℕ | R x y}.Finite) (V : Ultrafilter ℕ) :
    ∃ g : ℕ → ℕ, ∃ X ∈ V, Monotone g ∧ Function.Surjective g ∧
      ∀ ⦃x : ℕ⦄, x ∈ X → ∀ ⦃y : ℕ⦄, R x y → g y = g x := by
  let bound : ℕ → ℕ := fun B ↦ by
    classical exact ((Finset.range B).biUnion fun x ↦ (hfin x).toFinset).sup (· + 1)
  have hbound : ∀ {B x y : ℕ}, x < B → R x y → y < bound B := fun {B x y} hx hR ↦ by
    classical
    have hmem : y ∈ (Finset.range B).biUnion fun z ↦ (hfin z).toFinset :=
      Finset.mem_biUnion.mpr ⟨x, Finset.mem_range.mpr hx, (hfin x).mem_toFinset.mpr hR⟩
    exact Finset.le_sup (f := (· + 1)) hmem
  let a : ℕ → ℕ := Nat.rec 0 fun _ ak ↦ max (ak + 1) (bound (ak + 1))
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (a k)) (le_max_left (a k + 1) (bound (a k + 1)))
  have hex : ∀ x : ℕ, ∃ k : ℕ, x < a (k + 1) := fun x ↦
    ⟨x, (Nat.lt_succ_self x).trans_le (ha_strict.id_le (x + 1))⟩
  let φ : ℕ → ℕ := fun x ↦ Nat.find (hex x)
  have hφ_lt : ∀ x : ℕ, x < a (φ x + 1) := fun x ↦ Nat.find_spec (hex x)
  have hφ_mono : Monotone φ := fun x y hxy ↦
    Nat.find_min' (hex x) (lt_of_le_of_lt hxy (hφ_lt y))
  have hφ_surj : Function.Surjective φ := fun k ↦ by
    have hle : φ (a k) ≤ k := Nat.find_min' (hex (a k)) (ha_strict (Nat.lt_succ_self k))
    have hge : k ≤ φ (a k) := not_lt.mp fun hlt ↦
      not_le_of_gt (hφ_lt (a k)) (ha_strict.monotone (Nat.succ_le_of_lt hlt))
    exact ⟨a k, le_antisymm hle hge⟩
  have hφ_step : ∀ {x y : ℕ}, R x y → φ y ≤ φ x + 1 := fun {x y} hR ↦ by
    have hy : y < a (φ x + 1 + 1) :=
      lt_of_lt_of_le (hbound (Nat.lt_succ_of_lt (hφ_lt x)) hR) (le_max_right _ _)
    exact Nat.find_min' (hex y) hy
  let Xr : ℕ → Set ℕ := fun r ↦ {x : ℕ | φ x % 3 = r}
  have huniv : (Xr 0 ∪ Xr 1) ∪ Xr 2 = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    change (φ x % 3 = 0 ∨ φ x % 3 = 1) ∨ φ x % 3 = 2
    omega
  have hmem_three : ∃ r : ℕ, r < 3 ∧ Xr r ∈ V := by
    have hmem : (Xr 0 ∪ Xr 1) ∪ Xr 2 ∈ V := huniv ▸ Filter.univ_mem
    rcases Ultrafilter.union_mem_iff.mp hmem with h01 | h2
    · rcases Ultrafilter.union_mem_iff.mp h01 with h0 | h1
      · exact ⟨0, by omega, h0⟩
      · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
  obtain ⟨r, hr, hXr⟩ := hmem_three
  refine ⟨modThreeCollapse r ∘ φ, Xr r, hXr, (monotone_modThreeCollapse r).comp hφ_mono,
    (surjective_modThreeCollapse hr).comp hφ_surj, fun x hx y hR ↦ ?_⟩
  exact modThreeCollapse_eq_of_close hr hx (hφ_step hR) (hφ_step (hsym hR))

private lemma exists_monotone_surjective_common_map {U V W : Ultrafilter ℕ} {f₁ f₂ : ℕ → ℕ}
    (hf₁ : ∀ y : ℕ, (f₁ ⁻¹' {y}).Finite) (hf₂ : ∀ y : ℕ, (f₂ ⁻¹' {y}).Finite)
    (hVU : Ultrafilter.map f₁ V = Ultrafilter.map f₁ U)
    (hVW : Ultrafilter.map f₂ V = Ultrafilter.map f₂ W) :
    ∃ g : ℕ → ℕ, Monotone g ∧ Function.Surjective g ∧
      Ultrafilter.map g U = Ultrafilter.map g V ∧ Ultrafilter.map g V = Ultrafilter.map g W := by
  let R : ℕ → ℕ → Prop := fun x y ↦ f₁ x = f₁ y ∨ f₂ x = f₂ y
  have hsym : ∀ ⦃x y : ℕ⦄, R x y → R y x := fun _ _ h ↦
    h.elim (fun h₁ ↦ Or.inl h₁.symm) (fun h₂ ↦ Or.inr h₂.symm)
  have hfin : ∀ x : ℕ, {y : ℕ | R x y}.Finite := fun x ↦
    ((hf₁ (f₁ x)).union (hf₂ (f₂ x))).subset fun y hy ↦
      hy.elim (fun h₁ ↦ Or.inl h₁.symm) (fun h₂ ↦ Or.inr h₂.symm)
  obtain ⟨g, X, hXV, hmono, hsurj, hrel⟩ := exists_monotone_surjective_eq_on_rel hsym hfin V
  have transfer : ∀ {Z : Ultrafilter ℕ} {f : ℕ → ℕ},
      (∀ x y : ℕ, f x = f y → R x y) → Ultrafilter.map f V = Ultrafilter.map f Z →
      Ultrafilter.map g Z = Ultrafilter.map g V := fun {Z f} hinjR hmap ↦ by
    refine Ultrafilter.eq_of_le (Filter.le_def.mpr fun A hAV ↦ ?_)
    have hAX : g ⁻¹' A ∩ X ∈ V := Filter.inter_mem (Ultrafilter.mem_map.mp hAV) hXV
    have hfV : f '' (g ⁻¹' A ∩ X) ∈ Ultrafilter.map f V :=
      Ultrafilter.mem_map.mpr (Filter.mem_of_superset hAX (Set.subset_preimage_image f _))
    have hpre : f ⁻¹' (f '' (g ⁻¹' A ∩ X)) ∈ Z := Ultrafilter.mem_map.mp (hmap ▸ hfV)
    exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset hpre fun y ⟨x, ⟨hxA, hxX⟩, hfx⟩ ↦ by
      change g y ∈ A; rw [hrel hxX (hinjR x y hfx)]; exact hxA)
  exact ⟨g, hmono, hsurj, transfer (fun _ _ h ↦ Or.inl h) hVU,
    (transfer (fun _ _ h ↦ Or.inr h) hVW).symm⟩

/-- Monotone-surjection characterization of near coherence on $\mathbb{N}$. -/
theorem areNearlyCoherent_iff_exists_monotone_surjective {U V : Ultrafilter ℕ} :
    U.AreNearlyCoherent V ↔
      ∃ g : ℕ → ℕ, Monotone g ∧ Function.Surjective g ∧
        Ultrafilter.map g U = Ultrafilter.map g V := by
  refine ⟨fun ⟨f, hf, hEq⟩ ↦ ?_, fun ⟨g, hmono, hsurj, hEq⟩ ↦
    ⟨g, finite_preimage_singleton_of_monotone_surjective hmono hsurj, hEq⟩⟩
  obtain ⟨g, hmono, hsurj, hUV, _⟩ := exists_monotone_surjective_common_map hf
    (fun y ↦ by simp) hEq.symm (rfl : Ultrafilter.map id V = _)
  exact ⟨g, hmono, hsurj, hUV⟩

/-- Near coherence of ultrafilters on $\mathbb{N}$ is transitive. -/
@[trans]
theorem AreNearlyCoherent.trans {U V W : Ultrafilter ℕ} (hUV : U.AreNearlyCoherent V)
    (hVW : V.AreNearlyCoherent W) : U.AreNearlyCoherent W := by
  rcases hUV with ⟨f₁, hf₁, hEq₁⟩
  rcases hVW with ⟨f₂, hf₂, hEq₂⟩
  obtain ⟨g, hmono, hsurj, h₁, h₂⟩ :=
    exists_monotone_surjective_common_map hf₁ hf₂ hEq₁.symm hEq₂
  exact ⟨g, finite_preimage_singleton_of_monotone_surjective hmono hsurj, h₁.trans h₂⟩

/-- Near coherence is an equivalence relation on `Ultrafilter ℕ`. -/
theorem equivalence_areNearlyCoherent : Equivalence AreNearlyCoherent :=
  ⟨AreNearlyCoherent.refl, AreNearlyCoherent.symm, AreNearlyCoherent.trans⟩

/-- Rudin–Keisler equivalent ultrafilters on $\mathbb{N}$ are nearly coherent. -/
theorem RudinKeislerEquiv.areNearlyCoherent {U V : Ultrafilter ℕ}
    (h : U.RudinKeislerEquiv V) : U.AreNearlyCoherent V := by
  obtain ⟨e, rfl⟩ := rudinKeislerEquiv_nat_iff_exists_equiv.mp h
  let R : ℕ → ℕ → Prop := fun x y ↦ y = e x ∨ x = e y
  have hsym : ∀ ⦃x y : ℕ⦄, R x y → R y x := fun _ _ hr ↦ hr.symm
  have hfin : ∀ x : ℕ, {y : ℕ | R x y}.Finite := fun x ↦
    ((Set.finite_singleton (e x)).union (Set.finite_singleton (e.symm x))).subset fun y hy ↦
      hy.elim (fun h₁ ↦ Or.inl h₁) (fun h₂ ↦ Or.inr (e.eq_symm_apply.mpr h₂.symm))
  obtain ⟨g, X, hXV, hmono, hsurj, hrel⟩ := exists_monotone_surjective_eq_on_rel hsym hfin V
  refine ⟨g, finite_preimage_singleton_of_monotone_surjective hmono hsurj, ?_⟩
  rw [Ultrafilter.map_map]
  refine Ultrafilter.ext (Filter.ext_iff.mp (Filter.map_congr ?_))
  filter_upwards [hXV] with x hx
  exact hrel hx (Or.inl rfl)

/-- Instantiation of `Ultrafilter.NearCoherenceOfFilters` on a pair of free ultrafilters. -/
theorem NearCoherenceOfFilters.areNearlyCoherent (h : NearCoherenceOfFilters)
    {U V : Ultrafilter ℕ} (hU : U.IsFree) (hV : V.IsFree) : U.AreNearlyCoherent V :=
  h U V hU hV

/-- Characterization of `Ultrafilter.NearCoherenceOfFilters` via monotone surjections. -/
theorem nearCoherenceOfFilters_iff_exists_monotone_surjective :
    NearCoherenceOfFilters ↔
      ∀ U V : Ultrafilter ℕ, U.IsFree → V.IsFree →
        ∃ g : ℕ → ℕ, Monotone g ∧ Function.Surjective g ∧
          Ultrafilter.map g U = Ultrafilter.map g V := by
  simp only [nearCoherenceOfFilters_iff, areNearlyCoherent_iff_exists_monotone_surjective]

/-- Any two principal ultrafilters on $\mathbb{N}$ are nearly coherent. -/
theorem areNearlyCoherent_pure (m n : ℕ) :
    (pure m : Ultrafilter ℕ).AreNearlyCoherent (pure n) := by
  let B : ℕ := max m n + 1
  let f : ℕ → ℕ := fun x ↦ x / B
  have hf : ∀ y : ℕ, (f ⁻¹' {y}).Finite := fun y ↦
    (Set.finite_lt_nat ((y + 1) * B)).subset fun x hx ↦
      Set.mem_Iio.mpr <| by
        have hEq : x / B = y := hx
        have hpos : 0 < B := by omega
        exact (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
  have hm : f m = 0 := Nat.div_eq_of_lt (by omega)
  have hn : f n = 0 := Nat.div_eq_of_lt (by omega)
  refine ⟨f, hf, ?_⟩
  rw [Ultrafilter.map_pure, Ultrafilter.map_pure, hm, hn]

/-- Pushforward along a finite-to-one map on $\mathbb{N}$ preserves and reflects freeness. -/
theorem isFree_map_iff_of_finite_fibers {U : Ultrafilter ℕ} {f : ℕ → ℕ}
    (hf : ∀ y : ℕ, (f ⁻¹' {y}).Finite) : (Ultrafilter.map f U).IsFree ↔ U.IsFree := by
  rw [isFree_iff_notMem_of_finite, isFree_iff_notMem_of_finite]
  refine ⟨fun h S hS hSU ↦ h (f '' S) (hS.image f)
    (Ultrafilter.mem_map.mpr (Filter.mem_of_superset hSU (Set.subset_preimage_image f _))),
    fun h T hT hTU ↦ ?_⟩
  have hpre : (f ⁻¹' T).Finite := by
    have hEq : f ⁻¹' T = ⋃ y ∈ T, f ⁻¹' {y} := by ext x; simp
    rw [hEq]
    exact hT.biUnion fun y _ ↦ hf y
  exact h (f ⁻¹' T) hpre (Ultrafilter.mem_map.mp hTU)

/-- Near coherence on $\mathbb{N}$ preserves and reflects freeness. -/
theorem AreNearlyCoherent.isFree_iff {U V : Ultrafilter ℕ} (h : U.AreNearlyCoherent V) :
    U.IsFree ↔ V.IsFree := by
  rcases h with ⟨f, hf, hEq⟩
  rw [← isFree_map_iff_of_finite_fibers hf, hEq, isFree_map_iff_of_finite_fibers hf]

/-- No principal ultrafilter on $\mathbb{N}$ is nearly coherent to a free ultrafilter. -/
theorem not_areNearlyCoherent_pure_of_isFree (n : ℕ) {U : Ultrafilter ℕ} (hU : U.IsFree) :
    ¬ (pure n : Ultrafilter ℕ).AreNearlyCoherent U :=
  fun h ↦ not_isFree_pure n (h.isFree_iff.mpr hU)

/-- Sharpness of freeness in `NearCoherenceOfFilters`: it is false in $\mathrm{ZFC}$ that all
ultrafilters on $\mathbb{N}$ are nearly coherent. -/
theorem not_forall_areNearlyCoherent : ¬ ∀ U V : Ultrafilter ℕ, U.AreNearlyCoherent V :=
  fun h ↦ not_areNearlyCoherent_pure_of_isFree 0 (isFree_hyperfilter ℕ) (h (pure 0) _)

/-- If a $q$-point $U$ is nearly coherent to $V$, then $U \le_{\mathrm{RK}} V$. -/
theorem IsQPoint.rudinKeislerLe_of_areNearlyCoherent {U V : Ultrafilter ℕ} (hU : U.IsQPoint)
    (hUV : U.AreNearlyCoherent V) : U.RudinKeislerLe V := by
  rcases hUV with ⟨f, hf, hEq⟩
  have halm : (U : Filter ℕ).IsAlmostInjMod f :=
    Filter.isAlmostInjMod_iff.mpr ⟨Set.univ, Filter.univ_mem, fun y ↦ by simpa using hf y⟩
  have heq : (Ultrafilter.map f U).RudinKeislerEquiv U :=
    hU.rudinKeislerEquiv_map_of_isAlmostInjMod halm
  exact heq.rudinKeislerLe_symm.trans (hEq ▸ rudinKeislerLe_map f V)

/-- Any two nearly coherent $q$-points on $\mathbb{N}$ are Rudin–Keisler equivalent. -/
theorem IsQPoint.rudinKeislerEquiv_of_areNearlyCoherent {U V : Ultrafilter ℕ}
    (hU : U.IsQPoint) (hV : V.IsQPoint) (hUV : U.AreNearlyCoherent V) :
    U.RudinKeislerEquiv V :=
  rudinKeislerLe_and_symm_iff_rudinKeislerEquiv.mp
    ⟨hU.rudinKeislerLe_of_areNearlyCoherent hUV,
      hV.rudinKeislerLe_of_areNearlyCoherent hUV.symm⟩

/-- Under `NearCoherenceOfFilters`, any two $q$-points on $\mathbb{N}$ are Rudin–Keisler
equivalent. -/
theorem NearCoherenceOfFilters.rudinKeislerEquiv_of_isQPoint (hNCF : NearCoherenceOfFilters)
    {U V : Ultrafilter ℕ} (hU : U.IsQPoint) (hV : V.IsQPoint) : U.RudinKeislerEquiv V :=
  hU.rudinKeislerEquiv_of_areNearlyCoherent hV (hNCF.areNearlyCoherent hU.isFree hV.isFree)

/-- Any $q$-point on $\mathbb{N}$ that is nearly coherent to a $p$-point is selective. -/
theorem IsQPoint.isSelective_of_areNearlyCoherent_isPPoint {U V : Ultrafilter ℕ}
    (hU : U.IsQPoint) (hV : V.IsPPoint) (hUV : U.AreNearlyCoherent V) : U.IsSelective :=
  isSelective_iff_isPPoint_and_isQPoint.mpr
    ⟨hV.of_rudinKeislerLe (hU.rudinKeislerLe_of_areNearlyCoherent hUV) hU.le_cofinite, hU⟩

/-- Elimination of `Ultrafilter.NoQPoints` on an arbitrary ultrafilter on $\mathbb{N}$. -/
theorem NoQPoints.not_isQPoint (h : NoQPoints) (U : Ultrafilter ℕ) : ¬ U.IsQPoint :=
  noQPoints_iff.mp h U

/-- Under `Ultrafilter.NoQPoints`, no ultrafilter on $\mathbb{N}$ is selective. -/
theorem NoQPoints.not_isSelective (h : NoQPoints) (U : Ultrafilter ℕ) : ¬ U.IsSelective :=
  fun hU ↦ h.not_isQPoint U hU.isQPoint

/-- Under $2^{\aleph_0} = \aleph_1$ (`𝔠 = ℵ₁`), `Ultrafilter.NoQPoints` fails. -/
theorem not_noQPoints_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ¬ NoQPoints :=
  fun h ↦ let ⟨U, hU⟩ := exists_isQPoint_of_continuum_eq_aleph_one hCH; h.not_isQPoint U hU

end Ultrafilter
