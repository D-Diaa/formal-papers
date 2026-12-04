module

public import PaperLib.Algebra.Star.Sesquilinear
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! # Anisotropic Hermitian Spaces and Uniqueness of Maximal Lattices
Full-rank ambient lattices, primitive vectors, norm-bounded and maximal lattices, involution-
invariant discrete valuations, and maximal-lattice uniqueness on anisotropic Hermitian spaces over
DVRs, with hyperbolic sharpness (Jacobowitz 1962, §10 — Shimura 2010, Ch. 5).

## Main declarations
* `IsFullLattice`, `IsPrimitiveInLattice`, `IsFullLattice.free`,
  `IsFullLattice.exists_basis_eq_span`, `IsFullLattice.exists_primitive_smul`,
  `IsFullLattice.exists_primitive_isotropic`, `normBallSet`, `IsNormBounded`,
  `IsMaximalNormLattice`, `IsAnisotropicHermitian`, `unique_maximalNormLattice_of_normSubmodule`,
  `not_isFullLattice_of_coe_eq_normBallSet_of_isotropic`.
* `dvrOrd`, `dvrAddVal`, `dvrValBall`, `dvrFracIdeal`, `dvrAddVal_star`, `rankOneHermitianForm`,
  `binaryDiagForm`, `unique_maximalNormLattice_rankOne`,
  `existsUnique_maximalNormLattice_of_finrank_eq_one`, `HasValuationSchwarz`, `schwarzNormLattice`,
  `IsAnisotropicHermitian.exists_orthogonal_basis`,
  `unique_maximalNormLattice_of_hasValuationSchwarz`,
  `unique_maximalNormLattice_binary_of_odd_ord_add`,
  `unique_maximalNormLattice_binary_of_unit_norm_sum`.
* `hermitianHyperbolicForm`, `hyperbolicScaleEquiv`, `hyperbolicMaximalLattice`,
  `isMaximalNormLattice_hyperbolicMaximalLattice`, `hyperbolicMaximalLattice_injective`,
  `exists_laurent_complex_anisotropic_and_hyperbolic_witnesses`. -/
@[expose] public section
open scoped nonZeroDivisors PowerSeries LaurentSeries
namespace HermitianLattices.AnisotropicLattices
/-! ### Part 1: Full-Rank Ambient Lattices, PID Bases, and Primitive Vectors -/
/-- Full-rank `R`-lattice `L ≤ V` inside an `E`-module (`\label{def:anisotropic-full-lattice}`). -/
def IsFullLattice (R E : Type*) {V : Type*} [CommRing R] [CommRing E]
    [AddCommGroup V] [Module R V] [Module E V] (L : Submodule R V) : Prop :=
  L.FG ∧ Submodule.span E (L : Set V) = ⊤
/-- Primitive vector `e ∈ L` inside an `E`-module (`\label{def:anisotropic-full-lattice}`). -/
def IsPrimitiveInLattice (R E : Type*) {V : Type*} [CommRing R] [CommRing E] [Algebra R E]
    [AddCommGroup V] [Module R V] [Module E V] (L : Submodule R V) (e : V) : Prop :=
  e ∈ L ∧ e ≠ 0 ∧ ∀ a : E, a • e ∈ L ↔ a ∈ Set.range (algebraMap R E)
theorem isFullLattice_bot_of_subsingleton (R E : Type*) {V : Type*} [CommRing R] [CommRing E]
    [AddCommGroup V] [Module R V] [Module E V] [Subsingleton V] :
    IsFullLattice R E (⊥ : Submodule R V) := ⟨Submodule.fg_bot, Subsingleton.elim _ _⟩
theorem not_isFullLattice_bot_of_nontrivial (R E : Type*) {V : Type*} [CommRing R] [CommRing E]
    [AddCommGroup V] [Module R V] [Module E V] [Nontrivial V] :
    ¬ IsFullLattice R E (⊥ : Submodule R V) := fun ⟨_, hspan⟩ ↦ by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv0 : v ∈ Submodule.span E ({(0 : V)} : Set V) := by
    rw [← Submodule.bot_coe (R := R), hspan]
    trivial
  exact hv (by simpa [Submodule.mem_span_singleton] using hv0)
theorem isFullLattice_span_range_basis (R : Type*) {E V ι : Type*} [CommRing R] [CommRing E]
    [Algebra R E] [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
    [Finite ι] (b : Module.Basis ι E V) : IsFullLattice R E (Submodule.span R (Set.range b)) :=
  ⟨Submodule.fg_span (Set.finite_range b), by rw [Submodule.span_span_of_tower, b.span_eq]⟩
theorem mem_span_range_basis_iff_repr_mem {R E V ι : Type*} [CommRing R] [CommRing E]
    [Algebra R E] [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
    [Finite ι] (b : Module.Basis ι E V) (w : V) :
    w ∈ Submodule.span R (Set.range b) ↔ ∀ i : ι, b.repr w i ∈ Set.range (algebraMap R E) := by
  cases nonempty_fintype ι
  refine ⟨fun hw ↦ ?_, fun hcoord ↦ ?_⟩
  · refine Submodule.span_induction ?_ (fun _ ↦ ⟨0, by simp⟩) ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩ i
      classical
      rw [b.repr_self, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
    · intro x y _ _ hx hy i
      obtain ⟨rx, hrx⟩ := hx i
      obtain ⟨ry, hry⟩ := hy i
      exact ⟨rx + ry, by simp [hrx, hry]⟩
    · intro r x _ hx i
      obtain ⟨rx, hrx⟩ := hx i
      refine ⟨r * rx, ?_⟩
      rw [(algebraMap_smul E r x).symm, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hrx, map_mul]
  · choose r hr using hcoord
    exact ((Finset.sum_congr rfl fun i _ ↦ by rw [← hr i, algebraMap_smul]).trans (b.sum_repr w)) ▸
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (r i) (Submodule.subset_span ⟨i, rfl⟩)
theorem isPrimitiveInLattice_basis (R : Type*) {E V ι : Type*} [CommRing R] [Field E]
    [Algebra R E] [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
    [Finite ι] (b : Module.Basis ι E V) (i : ι) :
    IsPrimitiveInLattice R E (Submodule.span R (Set.range b)) (b i) := by
  cases nonempty_fintype ι
  refine ⟨Submodule.subset_span ⟨i, rfl⟩, b.ne_zero i, fun a ↦ ?_⟩
  rw [mem_span_range_basis_iff_repr_mem b]
  refine ⟨fun h ↦ by simpa [b.repr_self] using h i, fun ⟨r, hr⟩ j ↦ ?_⟩
  classical
  rw [← hr, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
  split_ifs
  · exact ⟨r, rfl⟩
  · exact ⟨0, map_zero _⟩
theorem IsFullLattice.map_linearEquiv {R E V W : Type*} [CommRing R] [CommRing E] [Algebra R E]
    [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
    [AddCommGroup W] [Module R W] [Module E W] [IsScalarTower R E W]
    {L : Submodule R V} (hL : IsFullLattice R E L) (f : V ≃ₗ[E] W) :
    IsFullLattice R E (L.map (f.restrictScalars R).toLinearMap) := by
  refine ⟨hL.1.map _, ?_⟩
  change Submodule.span E (f.toLinearMap '' (L : Set V)) = ⊤
  rw [← LinearMap.map_span, hL.2, Submodule.map_top, LinearEquiv.range]
theorem IsFullLattice.prod {R E V₁ V₂ : Type*} [CommRing R] [CommRing E]
    [AddCommGroup V₁] [Module R V₁] [Module E V₁] [AddCommGroup V₂] [Module R V₂] [Module E V₂]
    {L₁ : Submodule R V₁} {L₂ : Submodule R V₂}
    (h₁ : IsFullLattice R E L₁) (h₂ : IsFullLattice R E L₂) :
    IsFullLattice R E (L₁.prod L₂) :=
  ⟨h₁.1.prod h₂.1, eq_top_iff.mpr fun ⟨v₁, v₂⟩ _ ↦ by
    have hleft := Submodule.span_induction (p := fun x _ ↦ (x, (0 : V₂)) ∈ Submodule.span E
        ((L₁.prod L₂ : Submodule R (V₁ × V₂)) : Set (V₁ × V₂)))
      (fun x hx ↦ Submodule.subset_span ⟨hx, L₂.zero_mem⟩) (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ by simpa using Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by simpa using Submodule.smul_mem _ c hx)
      (h₁.2.symm ▸ (Submodule.mem_top : v₁ ∈ ⊤))
    have hright := Submodule.span_induction (p := fun y _ ↦ ((0 : V₁), y) ∈ Submodule.span E
        ((L₁.prod L₂ : Submodule R (V₁ × V₂)) : Set (V₁ × V₂)))
      (fun y hy ↦ Submodule.subset_span ⟨L₁.zero_mem, hy⟩) (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ by simpa using Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by simpa using Submodule.smul_mem _ c hx)
      (h₂.2.symm ▸ (Submodule.mem_top : v₂ ∈ ⊤))
    simpa using Submodule.add_mem _ hleft hright⟩
theorem IsFullLattice.finite_module {R E V : Type*} [CommRing R] [CommRing E]
    [AddCommGroup V] [Module R V] [Module E V] {L : Submodule R V}
    (hL : IsFullLattice R E L) : Module.Finite R L := Module.Finite.iff_fg.mpr hL.1
theorem IsFullLattice.finiteDimensional {R E V : Type*} [CommRing R] [Field E] [Algebra R E]
    [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
    {L : Submodule R V} (hL : IsFullLattice R E L) : FiniteDimensional E V := by
  obtain ⟨s, hs⟩ := hL.1
  have htop : Submodule.span E (Submodule.span R (s : Set V) : Set V) = ⊤ := by rw [hs, hL.2]
  rw [Submodule.span_span_of_tower] at htop
  exact Module.finite_def.mpr ⟨s, htop⟩
section PidLattice
variable {R E V : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
/-- Over a PID `R`, every full `R`-lattice `L` is free (`\label{lem:anisotropic-pid-basis}`). -/
theorem IsFullLattice.free {L : Submodule R V} (hL : IsFullLattice R E L) : Module.Free R L := by
  have : Module.Finite R L := hL.finite_module
  have htfV : Module.IsTorsionFree R V := Module.isTorsionFree_iff_smul_eq_zero.mpr fun r v hrv ↦ by
    by_cases hr : r = 0
    · exact Or.inl hr
    · have hrE : algebraMap R E r ≠ 0 := fun h0 ↦
        hr (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
      have hsmul : (algebraMap R E r) • v = 0 := by rwa [algebraMap_smul]
      exact Or.inr ((smul_eq_zero.mp hsmul).resolve_left hrE)
  have : Module.IsTorsionFree R L := Module.isTorsionFree_iff_smul_eq_zero.mpr fun r x hrx ↦
    (Module.isTorsionFree_iff_smul_eq_zero.mp htfV r (x : V) (congrArg Subtype.val hrx)).imp_right
      Subtype.ext
  exact Module.free_of_finite_type_torsion_free'
/-- Over a PID `R`, every full `R`-lattice is the `R`-span of an `E`-basis of `V`
(`\label{lem:anisotropic-pid-basis}`). -/
theorem IsFullLattice.exists_basis_eq_span {L : Submodule R V}
    (hL : IsFullLattice R E L) :
    ∃ b : Module.Basis (Fin (Module.finrank E V)) E V, L = Submodule.span R (Set.range b) := by
  have : Module.Finite R L := hL.finite_module
  have : Module.Free R L := hL.free
  let bL : Module.Basis (Fin (Module.finrank R L)) R L := Module.finBasis R L
  let v : Fin (Module.finrank R L) → V := fun i ↦ (bL i : V)
  have hspanR : Submodule.span R (Set.range v) = L := by
    have hmap : Submodule.span R (Set.range v) = (Submodule.span R (Set.range bL)).map L.subtype :=
      (congrArg (Submodule.span R) (Set.ext fun x ↦ by simp [v])).trans
        (LinearMap.map_span _ _).symm
    rw [hmap, bL.span_eq, Submodule.map_subtype_top]
  have hspanE : ⊤ ≤ Submodule.span E (Set.range v) := by
    rw [← Submodule.span_span_of_tower R, hspanR, hL.2]
  have hli : LinearIndependent E v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ c
    choose r hr using hd
    have hdE : algebraMap R E (d : R) ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero d.2 (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
    have hsumR : ∑ j : Fin (Module.finrank R L), (r j) • bL j = 0 := Subtype.ext <| by
      push_cast
      have hmul : (algebraMap R E (d : R)) • ∑ j, c j • v j = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at hmul
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmul
      rw [← algebraMap_smul E (r j) (v j),
        (by simpa [Algebra.smul_def] using hr j : algebraMap R E (r j) = _), mul_smul]
    have hri := hr i
    rw [Fintype.linearIndependent_iff.mp bL.linearIndependent r hsumR i, map_zero] at hri
    exact (mul_eq_zero.mp (by simpa [Algebra.smul_def] using hri.symm)).resolve_left hdE
  let bV : Module.Basis (Fin (Module.finrank R L)) E V := Module.Basis.mk hli hspanE
  refine ⟨bV.reindex (finCongr (by simpa using (Module.finrank_eq_card_basis bV).symm)), ?_⟩
  rw [Module.Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
    Module.Basis.coe_mk hli hspanE, hspanR]
/-- **Primitive Vector Theorem** (`\label{thm:anisotropic-primitive-vector}`). -/
theorem IsFullLattice.exists_primitive_smul {L : Submodule R V} (hL : IsFullLattice R E L)
    {v : V} (hv : v ≠ 0) :
    ∃ (c : Eˣ) (e : V), e = (c : E) • v ∧ IsPrimitiveInLattice R E L e ∧
      L ⊓ (Submodule.span E {v}).restrictScalars R = Submodule.span R {e} := by
  have : FiniteDimensional E V := hL.finiteDimensional
  obtain ⟨b, hb⟩ := hL.exists_basis_eq_span
  have hex_i : ∃ i : Fin (Module.finrank E V), b.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (b.repr.injective ((Finsupp.ext hall).trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := hex_i
  obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := R) (b.repr v i₀)
  have hp_ne : p ≠ 0 := fun hp0 ↦ hi₀ (by rw [← hpq, hp0, map_zero, zero_div])
  have hpE_ne : algebraMap R E p ≠ 0 := fun h0 ↦
    hp_ne (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
  let Iv : Submodule R E := L.comap ((LinearMap.toSpanSingleton E V v).restrictScalars R)
  have hIv_range : ∀ a : E, a ∈ Iv → a * algebraMap R E p ∈ Set.range (algebraMap R E) :=
    fun a ha ↦ by
      have hav : a • v ∈ Submodule.span R (Set.range b) := by
        rw [← hb]
        exact ha
      obtain ⟨r₀, hr₀⟩ := (mem_span_range_basis_iff_repr_mem b (a • v)).mp hav i₀
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hr₀
      have hq_ne : algebraMap R E (q : R) ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero hq (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
      exact ⟨r₀ * (q : R), by rw [map_mul, hr₀, ← hpq, mul_assoc, div_mul_cancel₀ _ hq_ne]⟩
  let J : Ideal R :=
    { carrier := {s : R | ∃ a ∈ Iv, algebraMap R E s = a * algebraMap R E p}
      zero_mem' := ⟨0, Iv.zero_mem, by simp⟩
      add_mem' := fun ⟨a₁, ha₁, hs₁⟩ ⟨a₂, ha₂, hs₂⟩ ↦
        ⟨a₁ + a₂, Iv.add_mem ha₁ ha₂, by rw [map_add, hs₁, hs₂, add_mul]⟩
      smul_mem' := fun r {_} ⟨a, ha, hs⟩ ↦
        ⟨r • a, Iv.smul_mem r ha, by rw [smul_eq_mul, map_mul, hs, Algebra.smul_def, mul_assoc]⟩ }
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J
  obtain ⟨d₀, hd₀⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ (b.repr v)
  choose r_d hr_d using hd₀
  have hd₀_Iv : algebraMap R E (d₀ : R) ∈ Iv := by
    change (algebraMap R E (d₀ : R)) • v ∈ L
    rw [hb, mem_span_range_basis_iff_repr_mem b]
    exact fun i ↦ ⟨r_d i, by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      simpa [Algebra.smul_def] using hr_d i⟩
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hdJ : (d₀ : R) * p ∈ J := ⟨algebraMap R E (d₀ : R), hd₀_Iv, map_mul _ _ p⟩
    rw [hg, hg0, Ideal.mem_span_singleton, zero_dvd_iff] at hdJ
    exact mul_ne_zero (nonZeroDivisors.ne_zero d₀.2) hp_ne hdJ
  obtain ⟨c₀, hc₀_Iv, hc₀_eq⟩ : g ∈ J := hg ▸ Ideal.subset_span rfl
  have hc₀_ne : c₀ ≠ 0 := fun hc0 ↦ hg_ne <| IsFractionRing.injective R E <| by
    rw [hc0, zero_mul] at hc₀_eq
    exact hc₀_eq.trans (map_zero _).symm
  have factor_Iv : ∀ a : E, a ∈ Iv → ∃ r : R, algebraMap R E r * c₀ = a := fun a ha ↦ by
    obtain ⟨s, hs⟩ := hIv_range a ha
    have hsJ : s ∈ J := ⟨a, ha, hs⟩
    rw [hg, Ideal.mem_span_singleton] at hsJ
    obtain ⟨r, rfl⟩ := hsJ
    have hmul : (algebraMap R E r * c₀ - a) * algebraMap R E p = 0 := by
      calc
        (algebraMap R E r * c₀ - a) * algebraMap R E p =
            algebraMap R E r * (c₀ * algebraMap R E p) - a * algebraMap R E p := by ring
        _ = algebraMap R E (g * r) - a * algebraMap R E p := by rw [← hc₀_eq, map_mul, mul_comm]
        _ = 0 := sub_eq_zero.mpr hs
    exact ⟨r, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpE_ne)⟩
  refine ⟨Units.mk0 c₀ hc₀_ne, c₀ • v, rfl, ⟨hc₀_Iv, smul_ne_zero hc₀_ne hv, fun a ↦ ?_⟩, ?_⟩
  · refine ⟨fun ha ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · have hac : a * c₀ ∈ Iv := by
        change (a * c₀) • v ∈ L
        rwa [mul_smul]
      obtain ⟨r, hr⟩ := factor_Iv (a * c₀) hac
      exact ⟨r, mul_right_cancel₀ hc₀_ne hr⟩
    · rw [← hr, algebraMap_smul]
      exact L.smul_mem r hc₀_Iv
  · ext w
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
    refine ⟨?_, fun ⟨r, hrw⟩ ↦ ?_⟩
    · rintro ⟨hwL, a, rfl⟩
      obtain ⟨r, hr⟩ := factor_Iv a hwL
      exact ⟨r, by rw [← algebraMap_smul E r (c₀ • v), ← mul_smul, hr]⟩
    · refine ⟨hrw ▸ L.smul_mem r hc₀_Iv, algebraMap R E r * c₀, ?_⟩
      rw [← hrw, mul_smul, algebraMap_smul]
/-- **Primitive Isotropic Vector Corollary** (`\label{thm:anisotropic-primitive-vector}`). -/
theorem IsFullLattice.exists_primitive_isotropic [StarRing E] {L : Submodule R V}
    (hL : IsFullLattice R E L) (h : V →ₗ⋆[E] V →ₗ[E] E) {v : V} (hv : v ≠ 0) (hiso : h v v = 0) :
    ∃ (c : Eˣ) (e : V), e = (c : E) • v ∧ IsPrimitiveInLattice R E L e ∧ h e e = 0 := by
  obtain ⟨c, e, rfl, hprim, _⟩ := hL.exists_primitive_smul hv
  refine ⟨c, (c : E) • v, rfl, hprim, ?_⟩
  rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, hiso, smul_zero, smul_zero]
end PidLattice
/-- The *`I₀`-norm ball* `{v : V | h v v ∈ I₀}` (`\label{def:anisotropic-maximal-lattice}`). -/
def normBallSet {E V : Type*} [CommRing E] [StarRing E] [AddCommGroup V] [Module E V]
    (I₀ : Set E) (h : V →ₗ⋆[E] V →ₗ[E] E) : Set V := {v : V | h v v ∈ I₀}
@[scoped simp, grind =] theorem mem_normBallSet_iff {E V : Type*} [CommRing E] [StarRing E]
    [AddCommGroup V] [Module E V] {I₀ : Set E} {h : V →ₗ⋆[E] V →ₗ[E] E} {v : V} :
    v ∈ normBallSet I₀ h ↔ h v v ∈ I₀ := Iff.rfl
/-- `h` is *anisotropic Hermitian* (`\label{def:anisotropic-maximal-lattice}`). -/
def IsAnisotropicHermitian {E V : Type*} [CommRing E] [StarRing E] [AddCommGroup V] [Module E V]
    (h : V →ₗ⋆[E] V →ₗ[E] E) : Prop := h.IsSymm ∧ ∀ v : V, h v v = 0 → v = 0
theorem isAnisotropicHermitian_of_subsingleton {E V : Type*} [CommRing E] [StarRing E]
    [AddCommGroup V] [Module E V] [Subsingleton V] {h : V →ₗ⋆[E] V →ₗ[E] E} (hsymm : h.IsSymm) :
    IsAnisotropicHermitian h := ⟨hsymm, fun v _ ↦ Subsingleton.elim v 0⟩
theorem IsAnisotropicHermitian.nondegenerate_top {E V : Type*} [CommRing E] [StarRing E]
    [AddCommGroup V] [Module E V] {h : V →ₗ⋆[E] V →ₗ[E] E} (haniso : IsAnisotropicHermitian h) :
    (⊤ : Submodule E V).IsNondegenerate h :=
  Submodule.isNondegenerate_iff.mpr (eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot E).mpr
    (haniso.2 v ((Submodule.mem_orthogonalRadical_iff.mp hv).2 v Submodule.mem_top)))
theorem IsAnisotropicHermitian.eq_bot_of_isIsotropic {E V : Type*} [CommRing E] [StarRing E]
    [AddCommGroup V] [Module E V] {h : V →ₗ⋆[E] V →ₗ[E] E}
    (haniso : IsAnisotropicHermitian h) {X : Submodule E V} (hX : X.IsIsotropic h) : X = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot E).mpr (haniso.2 x (hX hx x hx))
section NormLattices
variable {R E V : Type*} [CommRing R] [CommRing E] [StarRing E]
  [AddCommGroup V] [Module R V] [Module E V]
/-- `L ≤ V` is *`I₀`-norm-bounded* (`\label{def:anisotropic-maximal-lattice}`). -/
def IsNormBounded (I₀ : Set E) (h : V →ₗ⋆[E] V →ₗ[E] E) (L : Submodule R V) : Prop :=
  ∀ x ∈ L, h x x ∈ I₀
theorem isNormBounded_iff_subset_normBallSet {I₀ : Set E} {h : V →ₗ⋆[E] V →ₗ[E] E}
    {L : Submodule R V} : IsNormBounded I₀ h L ↔ (L : Set V) ⊆ normBallSet I₀ h := Iff.rfl
theorem isNormBounded_bot {I₀ : Set E} (h0 : (0 : E) ∈ I₀) (h : V →ₗ⋆[E] V →ₗ[E] E) :
    IsNormBounded I₀ h (⊥ : Submodule R V) := fun x hx ↦ by
  rw [Submodule.mem_bot] at hx
  simpa [hx] using h0
variable (R E) in
/-- `L ≤ V` is an *`I₀`-maximal norm lattice* (`\label{def:anisotropic-maximal-lattice}`). -/
def IsMaximalNormLattice (I₀ : Set E) (h : V →ₗ⋆[E] V →ₗ[E] E) (L : Submodule R V) : Prop :=
  IsFullLattice R E L ∧ IsNormBounded I₀ h L ∧
    ∀ M : Submodule R V, IsFullLattice R E M → L ≤ M → IsNormBounded I₀ h M → M = L
theorem isMaximalNormLattice_of_coe_eq_normBallSet {I₀ : Set E} {h : V →ₗ⋆[E] V →ₗ[E] E}
    {L_max : Submodule R V} (hfull : IsFullLattice R E L_max)
    (hset : (L_max : Set V) = normBallSet I₀ h) : IsMaximalNormLattice R E I₀ h L_max :=
  ⟨hfull, by rw [isNormBounded_iff_subset_normBallSet, hset], fun _ _ hle hMnorm ↦
    le_antisymm (fun x hx ↦ SetLike.mem_coe.mp (hset.symm ▸ (hMnorm x hx : x ∈ normBallSet I₀ h)))
      hle⟩
/-- Jacobowitz's Theorem 10.1 (`\label{thm:anisotropic-uniqueness-criterion}`). -/
theorem unique_maximalNormLattice_of_normSubmodule {I₀ : Set E} {h : V →ₗ⋆[E] V →ₗ[E] E}
    {L_max : Submodule R V} (hfull : IsFullLattice R E L_max)
    (hset : (L_max : Set V) = normBallSet I₀ h) :
    (∀ M : Submodule R V, IsNormBounded I₀ h M → M ≤ L_max) ∧
      ∀ L : Submodule R V, IsMaximalNormLattice R E I₀ h L ↔ L = L_max := by
  have hle_all : ∀ M : Submodule R V, IsNormBounded I₀ h M → M ≤ L_max :=
    fun _ hM x hx ↦ SetLike.mem_coe.mp (hset.symm ▸ (hM x hx : x ∈ normBallSet I₀ h))
  have hmax := isMaximalNormLattice_of_coe_eq_normBallSet hfull hset
  exact ⟨hle_all, fun L ↦ ⟨fun hL ↦ (hL.2.2 L_max hfull (hle_all L hL.2.1) hmax.2.1).symm,
    fun hEq ↦ hEq ▸ hmax⟩⟩
private theorem isNormBounded_map_unitaryIsometry_iff [Algebra R E] [IsScalarTower R E V]
    {I₀ : Set E} {h : V →ₗ⋆[E] V →ₗ[E] E} {g : V ≃ₗ[E] V} (hg : g ∈ h.unitaryIsometrySubgroup)
    {L : Submodule R V} :
    IsNormBounded I₀ h (L.map (g.restrictScalars R).toLinearMap) ↔ IsNormBounded I₀ h L :=
  ⟨fun hmap x hx ↦ (hg x x) ▸ hmap (g x) ⟨x, hx, rfl⟩,
   by rintro hL _ ⟨x, hx, rfl⟩
      exact (hg x x).symm ▸ hL x hx⟩
theorem isMaximalNormLattice_map_unitaryIsometry_iff [Algebra R E] [IsScalarTower R E V]
    {I₀ : Set E} {h : V →ₗ⋆[E] V →ₗ[E] E} {g : V ≃ₗ[E] V}
    (hg : g ∈ h.unitaryIsometrySubgroup) {L : Submodule R V} :
    IsMaximalNormLattice R E I₀ h (L.map (g.restrictScalars R).toLinearMap) ↔
      IsMaximalNormLattice R E I₀ h L := by
  have symm_mem : ∀ {u : V ≃ₗ[E] V}, u ∈ h.unitaryIsometrySubgroup →
      u.symm ∈ h.unitaryIsometrySubgroup :=
    fun {u} hu x y ↦ by simpa using (hu (u.symm x) (u.symm y)).symm
  have transport : ∀ {A : Submodule R V} {u : V ≃ₗ[E] V},
      u ∈ h.unitaryIsometrySubgroup → IsMaximalNormLattice R E I₀ h A →
        IsMaximalNormLattice R E I₀ h (A.map (u.restrictScalars R).toLinearMap) := by
    intro A u hu hA
    refine ⟨hA.1.map_linearEquiv u, (isNormBounded_map_unitaryIsometry_iff hu).mpr hA.2.1, ?_⟩
    intro M hMfull hle hMnorm
    let M' := M.map (u.symm.restrictScalars R).toLinearMap
    have hEq' : M' = A := hA.2.2 M' (hMfull.map_linearEquiv u.symm)
      (fun x hx ↦ ⟨u x, hle ⟨x, hx, rfl⟩, u.symm_apply_apply x⟩)
      ((isNormBounded_map_unitaryIsometry_iff (symm_mem hu)).mpr hMnorm)
    exact (Submodule.ext fun y ↦ by simp [M']).trans (congrArg _ hEq')
  refine ⟨fun hmap ↦ ?_, transport hg⟩
  have heq : (L.map (g.restrictScalars R).toLinearMap).map
      (g.symm.restrictScalars R).toLinearMap = L := Submodule.ext fun x ↦ by simp
  exact heq ▸ transport (symm_mem hg) hmap
theorem unitaryIsometry_stabilizes_of_unique_maximalNormLattice [Algebra R E] [IsScalarTower R E V]
    {I₀ : Set E} {h : V →ₗ⋆[E] V →ₗ[E] E} {L_max : Submodule R V}
    (huniq : ∀ L : Submodule R V, IsMaximalNormLattice R E I₀ h L ↔ L = L_max)
    {g : V ≃ₗ[E] V} (hg : g ∈ h.unitaryIsometrySubgroup) :
    L_max.map (g.restrictScalars R).toLinearMap = L_max :=
  (huniq _).mp ((isMaximalNormLattice_map_unitaryIsometry_iff hg).mpr ((huniq L_max).mpr rfl))
end NormLattices
/-- **Isotropic Line Obstruction** (`\label{thm:anisotropic-uniqueness-criterion}`). -/
theorem not_isFullLattice_of_coe_eq_normBallSet_of_isotropic {R E V : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field E] [StarRing E]
    [Algebra R E] [IsFractionRing R E] [AddCommGroup V] [Module R V] [Module E V]
    [IsScalarTower R E V] {I₀ : Set E} (h0 : (0 : E) ∈ I₀)
    {h : V →ₗ⋆[E] V →ₗ[E] E} {v : V} (hv : v ≠ 0) (hiso : h v v = 0)
    {L_max : Submodule R V} (hset : (L_max : Set V) = normBallSet I₀ h) :
    ¬ IsFullLattice R E L_max := fun hfull ↦ by
  obtain ⟨_, e, _, hprim, he_iso⟩ := hfull.exists_primitive_isotropic h hv hiso
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖE_ne : algebraMap R E ϖ ≠ 0 :=
    fun hz ↦ hϖ.ne_zero (IsFractionRing.injective R E (hz.trans (map_zero _).symm))
  have ha_ball : (algebraMap R E ϖ)⁻¹ • e ∈ normBallSet I₀ h := by
    rw [mem_normBallSet_iff, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, he_iso,
      smul_zero, smul_zero]
    exact h0
  rw [← hset] at ha_ball
  obtain ⟨r, hr⟩ := (hprim.2.2 (algebraMap R E ϖ)⁻¹).mp ha_ball
  exact hϖ.not_isUnit (IsUnit.of_mul_eq_one r (IsFractionRing.injective R E <| by
    rw [map_mul, map_one, hr, mul_inv_cancel₀ hϖE_ne]))
section DvrValuation
variable {R E : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
variable (R E) in
/-- Integer valuation order on `(R, E)` (`\label{def:anisotropic-dvr-valuation}`). -/
noncomputable def dvrOrd (x : E) : ℤ :=
  -WithZero.log (((IsDiscreteValuationRing.maximalIdeal R).valuation E) x)
@[simp] theorem dvrOrd_zero : dvrOrd R E (0 : E) = 0 := by simp [dvrOrd]
@[simp] theorem dvrOrd_one : dvrOrd R E (1 : E) = 0 := by simp [dvrOrd]
variable (R E) in
/-- Normalized `WithTop ℤ`-valued additive valuation (`\label{def:anisotropic-dvr-valuation}`). -/
noncomputable def dvrAddVal : AddValuation E (WithTop ℤ) :=
  AddValuation.of
    (fun x : E ↦ by classical exact if x = 0 then (⊤ : WithTop ℤ) else (dvrOrd R E x : WithTop ℤ))
    (by simp) (by simp)
    (fun x y ↦ by
      classical
      let v := (IsDiscreteValuationRing.maximalIdeal R).valuation E
      by_cases hx : x = 0
      · simp [hx]
      · by_cases hy : y = 0
        · simp [hy]
        · by_cases hxy : x + y = 0
          · simp [hxy]
          · simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe]
            have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
            have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
            have hvxy : v (x + y) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxy
            rcases le_total (v x) (v y) with hle | hle
            · exact (min_le_right _ _).trans (neg_le_neg
                ((WithZero.log_le_log hvxy hvy).mpr ((v.map_add x y).trans (max_eq_right hle).le)))
            · exact (min_le_left _ _).trans (neg_le_neg
                ((WithZero.log_le_log hvxy hvx).mpr ((v.map_add x y).trans (max_eq_left hle).le))))
    (fun x y ↦ by
      classical
      let v := (IsDiscreteValuationRing.maximalIdeal R).valuation E
      by_cases hx : x = 0
      · simp [hx]
      · by_cases hy : y = 0
        · simp [hy]
        · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
          simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_inj]
          change -WithZero.log (v (x * y)) = -WithZero.log (v x) + -WithZero.log (v y)
          rw [v.map_mul, WithZero.log_mul ((Valuation.ne_zero_iff v).mpr hx)
            ((Valuation.ne_zero_iff v).mpr hy)]
          ring)
theorem dvrAddVal_zero : dvrAddVal R E (0 : E) = ⊤ := (dvrAddVal R E).map_zero
theorem dvrAddVal_one : dvrAddVal R E (1 : E) = 0 := (dvrAddVal R E).map_one
theorem dvrAddVal_of_ne_zero {x : E} (hx : x ≠ 0) :
    dvrAddVal R E x = (dvrOrd R E x : WithTop ℤ) := by
  change (by classical exact if x = 0 then (⊤ : WithTop ℤ) else (dvrOrd R E x : WithTop ℤ)) = _
  simp [hx]
theorem dvrAddVal_eq_top_iff {x : E} : dvrAddVal R E x = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [dvrAddVal_of_ne_zero hx]
    exact ⟨fun h ↦ absurd h WithTop.coe_ne_top, fun h ↦ absurd h hx⟩
theorem dvrAddVal_mul (x y : E) : dvrAddVal R E (x * y) = dvrAddVal R E x + dvrAddVal R E y :=
  (dvrAddVal R E).map_mul x y
theorem dvrAddVal_add (x y : E) :
    min (dvrAddVal R E x) (dvrAddVal R E y) ≤ dvrAddVal R E (x + y) := (dvrAddVal R E).map_add x y
theorem dvrAddVal_zpow {x : E} (hx : x ≠ 0) (m : ℤ) :
    dvrAddVal R E (x ^ m) = ((m * dvrOrd R E x : ℤ) : WithTop ℤ) := by
  rw [dvrAddVal_of_ne_zero (zpow_ne_zero m hx), WithTop.coe_inj, dvrOrd, dvrOrd, map_zpow₀,
    WithZero.log_zpow]
  simp only [zsmul_eq_mul, Int.cast_id]
  ring
theorem dvrOrd_algebraMap_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) :
    dvrOrd R E (algebraMap R E ϖ) = 1 := by
  rw [dvrOrd, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDiscreteValuationRing.intValuation_maximalIdeal,
    IsDiscreteValuationRing.addVal_uniformizer hϖ]
  simp [← WithZero.exp_eq_coe_ofAdd]
theorem dvrAddVal_zpow_of_irreducible {ϖ : R} (hϖ : Irreducible ϖ) (m : ℤ) :
    dvrAddVal R E ((algebraMap R E ϖ) ^ m) = (m : WithTop ℤ) := by
  have hne : algebraMap R E ϖ ≠ 0 := fun h0 ↦
    hϖ.ne_zero (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
  rw [dvrAddVal_zpow hne m, dvrOrd_algebraMap_of_irreducible hϖ, mul_one]
theorem dvrAddVal_algebraMap_of_isUnit {u : R} (hu : IsUnit u) :
    dvrAddVal R E (algebraMap R E u) = 0 := by
  have hne : algebraMap R E u ≠ 0 := fun h0 ↦
    hu.ne_zero (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
  rw [dvrAddVal_of_ne_zero hne, ← WithTop.coe_zero, WithTop.coe_inj, dvrOrd,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDiscreteValuationRing.intValuation_maximalIdeal,
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu]
  simp [← WithZero.exp_eq_coe_ofAdd]
theorem nonneg_dvrAddVal_iff_mem_range_algebraMap {x : E} :
    (0 : WithTop ℤ) ≤ dvrAddVal R E x ↔ x ∈ Set.range (algebraMap R E) := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ by simp⟩
  · rw [dvrAddVal_of_ne_zero hx, ← WithTop.coe_zero, WithTop.coe_le_coe, dvrOrd]
    let v := (IsDiscreteValuationRing.maximalIdeal R).valuation E
    have hlog := WithZero.log_le_iff_le_exp (a := (0 : ℤ)) ((Valuation.ne_zero_iff v).mpr hx)
    rw [WithZero.exp_zero] at hlog
    let lx : ℤ := WithZero.log (v x)
    have hle : 0 ≤ -lx ↔ v x ≤ 1 := ⟨fun h ↦ hlog.mp (by omega), fun h ↦ by
      have h' : lx ≤ 0 := hlog.mpr h
      omega⟩
    change 0 ≤ -lx ↔ _
    rw [hle]
    exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one,
      fun ⟨r, hr⟩ ↦ hr ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ r⟩
theorem dvrAddVal_eq_zero_iff_exists_isUnit {x : E} :
    dvrAddVal R E x = 0 ↔ ∃ u : R, IsUnit u ∧ algebraMap R E u = x := by
  refine ⟨fun h0 ↦ ?_, fun ⟨u, hu, hux⟩ ↦ hux ▸ dvrAddVal_algebraMap_of_isUnit hu⟩
  have hx_ne : x ≠ 0 := fun hx0 ↦ WithTop.top_ne_zero (by rwa [hx0, dvrAddVal_zero] at h0)
  obtain ⟨u, rfl⟩ :=
    (nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R) (E := E)).mp (le_of_eq h0.symm)
  have hmul := dvrAddVal_mul (R := R) (algebraMap R E u) (algebraMap R E u)⁻¹
  rw [mul_inv_cancel₀ hx_ne, dvrAddVal_one, h0, zero_add] at hmul
  obtain ⟨w, hw⟩ := (nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R) (E := E)).mp hmul.le
  exact ⟨u, IsUnit.of_mul_eq_one w (IsFractionRing.injective R E <| by
    rw [map_mul, map_one, hw, mul_inv_cancel₀ hx_ne]), rfl⟩
variable (R E) in
/-- Valuation ball `{z : E | m ≤ dvrAddVal R E z}` (`\label{def:anisotropic-dvr-valuation}`). -/
def dvrValBall (m : ℤ) : Set E := {z : E | (m : WithTop ℤ) ≤ dvrAddVal R E z}
@[scoped simp, grind =] theorem mem_dvrValBall_iff {m : ℤ} {z : E} :
    z ∈ dvrValBall R E m ↔ (m : WithTop ℤ) ≤ dvrAddVal R E z := Iff.rfl
theorem dvrValBall_zero_eq_range_algebraMap : dvrValBall R E 0 = Set.range (algebraMap R E) :=
  Set.ext fun z ↦ by
    simpa using nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R) (E := E) (x := z)
variable (R E) in
/-- The `m`-th fractional ideal of `(R, E)` (`\label{def:anisotropic-dvr-valuation}`). -/
noncomputable def dvrFracIdeal (m : ℤ) : Submodule R E where
  carrier := dvrValBall R E m
  zero_mem' := by simp
  add_mem' hx hy := (le_min hx hy).trans (dvrAddVal_add _ _)
  smul_mem' r {_} hx := by
    rw [mem_dvrValBall_iff, Algebra.smul_def, dvrAddVal_mul]
    have hr := (nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R) (E := E)).mpr ⟨r, rfl⟩
    simpa using add_le_add hr hx
@[scoped simp, grind =] theorem mem_dvrFracIdeal_iff {m : ℤ} {z : E} :
    z ∈ dvrFracIdeal R E m ↔ (m : WithTop ℤ) ≤ dvrAddVal R E z := Iff.rfl
theorem dvrFracIdeal_eq_span_zpow {ϖ : R} (hϖ : Irreducible ϖ) (m : ℤ) :
    dvrFracIdeal R E m = Submodule.span R {(algebraMap R E ϖ) ^ m} := by
  have hπ_ne : algebraMap R E ϖ ≠ 0 := fun h0 ↦
    hϖ.ne_zero (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
  ext x
  rw [mem_dvrFracIdeal_iff, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hy : (0 : WithTop ℤ) ≤ dvrAddVal R E (x * (algebraMap R E ϖ) ^ (-m)) := by
      rw [dvrAddVal_mul, dvrAddVal_zpow_of_irreducible hϖ (-m)]
      have h0 : (0 : WithTop ℤ) = (m : WithTop ℤ) + ((-m : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
      exact h0.trans_le (add_le_add hx (le_refl _))
    obtain ⟨r, hr⟩ := (nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R) (E := E)).mp hy
    exact ⟨r, by rw [Algebra.smul_def, hr, mul_assoc, ← zpow_add₀ hπ_ne, neg_add_cancel,
      zpow_zero, mul_one]⟩
  · rw [← hr, Algebra.smul_def, dvrAddVal_mul, dvrAddVal_zpow_of_irreducible hϖ m]
    have hr0 := (nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R) (E := E)).mpr ⟨r, rfl⟩
    simpa using add_le_add hr0 (le_refl (m : WithTop ℤ))
theorem isFullLattice_dvrFracIdeal (m : ℤ) : IsFullLattice R E (dvrFracIdeal R E m) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ_ne : (algebraMap R E ϖ) ^ m ≠ 0 :=
    zpow_ne_zero m fun h0 ↦ hϖ.ne_zero (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
  rw [dvrFracIdeal_eq_span_zpow hϖ m]
  refine ⟨Submodule.fg_span_singleton _, eq_top_iff.mpr fun z _ ↦ ?_⟩
  rw [Submodule.span_span_of_tower, Submodule.mem_span_singleton]
  exact ⟨z * ((algebraMap R E ϖ) ^ m)⁻¹,
    by rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hπ_ne, mul_one]⟩
end DvrValuation
private theorem irreducible_star_of_irreducible {R : Type*} [CommRing R] [StarRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) : Irreducible (star ϖ) :=
  ⟨fun hu ↦ hϖ.not_isUnit (isUnit_star.mp hu), fun a b hab ↦
    (hϖ.isUnit_or_isUnit ((star_star ϖ).symm.trans (by rw [hab, star_mul, mul_comm]))).imp
      isUnit_star.mp isUnit_star.mp⟩
@[scoped simp] theorem addVal_star {R : Type*} [CommRing R] [IsDomain R] [StarRing R]
    [IsDiscreteValuationRing R] (r : R) :
    IsDiscreteValuationRing.addVal R (star r) = IsDiscreteValuationRing.addVal R r := by
  by_cases hr : r = 0
  · simp [hr]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
    let u_star : Rˣ := Units.map (starRingEnd R).toMonoidHom u
    have hstar : star ((u : R) * ϖ ^ n) = (u_star : R) * (star ϖ) ^ n := by
      rw [star_mul, star_pow, mul_comm]
      rfl
    rw [hstar, IsDiscreteValuationRing.addVal_def' u_star (irreducible_star_of_irreducible hϖ) n,
      IsDiscreteValuationRing.addVal_def' u hϖ n]
@[simp] theorem dvrAddVal_star {R E : Type*} [CommRing R] [IsDomain R] [StarRing R]
    [IsDiscreteValuationRing R] [Field E] [StarRing E] [Algebra R E] [IsFractionRing R E]
    [StarModule R E] (x : E) : dvrAddVal R E (star x) = dvrAddVal R E x := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hπ_ne : algebraMap R E ϖ ≠ 0 := fun h0 ↦
      hϖ.ne_zero (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
    let k := dvrOrd R E x
    have hu_val : dvrAddVal R E (x * (algebraMap R E ϖ) ^ (-k)) = 0 := by
      rw [dvrAddVal_mul, dvrAddVal_of_ne_zero hx, dvrAddVal_zpow_of_irreducible hϖ (-k),
        ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
    obtain ⟨u, hu, hu_eq⟩ := dvrAddVal_eq_zero_iff_exists_isUnit.mp hu_val
    have hx_eq : x = algebraMap R E u * (algebraMap R E ϖ) ^ k :=
      (by rw [mul_assoc, ← zpow_add₀ hπ_ne, neg_add_cancel, zpow_zero, mul_one] :
        x = (x * (algebraMap R E ϖ) ^ (-k)) * (algebraMap R E ϖ) ^ k).trans (by rw [hu_eq])
    have hstar_x : star x = algebraMap R E (star u) * (algebraMap R E (star ϖ)) ^ k := by
      rw [hx_eq, star_mul, ← starRingEnd_apply (x := (algebraMap R E ϖ) ^ k), map_zpow₀,
        starRingEnd_apply, ← algebraMap_star_comm, ← algebraMap_star_comm, mul_comm]
    rw [hstar_x, dvrAddVal_mul, dvrAddVal_algebraMap_of_isUnit (isUnit_star.mpr hu),
      dvrAddVal_zpow_of_irreducible (irreducible_star_of_irreducible hϖ) k, zero_add,
      dvrAddVal_of_ne_zero hx]

/-! ### Part 4: Rank-Zero and Rank-One Anisotropic Maximal Lattice Uniqueness -/

/-- Scaled rank-one sesquilinear form `⟨c⟩` on `E` (`\label{def:anisotropic-rank-one-binary}`). -/
def rankOneHermitianForm {E : Type*} [CommRing E] [StarRing E] (c : E) : E →ₗ⋆[E] E →ₗ[E] E :=
  LinearMap.mk₂'ₛₗ (starRingEnd E) (RingHom.id E) (fun x y ↦ star x * c * y)
    (fun _ _ _ ↦ by rw [star_add, add_mul, add_mul])
    (fun _ _ _ ↦ by
      simp only [smul_eq_mul, star_mul, starRingEnd_apply]
      ring)
    (fun _ _ _ ↦ mul_add _ _ _) (fun a x y ↦ mul_left_comm (star x * c) a y)
@[simp, grind =] theorem rankOneHermitianForm_apply {E : Type*} [CommRing E] [StarRing E]
    (c x y : E) : rankOneHermitianForm c x y = star x * c * y := rfl
theorem isSymm_rankOneHermitianForm {E : Type*} [CommRing E] [StarRing E] {c : E}
    (hc : IsSelfAdjoint c) : (rankOneHermitianForm c).IsSymm where
  eq x y := by
    simp only [rankOneHermitianForm_apply, starRingEnd_apply, star_mul, star_star, hc.star_eq]
    ring
/-- Binary diagonal sesquilinear form `⟨c₁, c₂⟩` (`\label{def:anisotropic-rank-one-binary}`). -/
def binaryDiagForm {E : Type*} [CommRing E] [StarRing E] (c₁ c₂ : E) :
    (E × E) →ₗ⋆[E] (E × E) →ₗ[E] E :=
  LinearMap.orthSumSesq (rankOneHermitianForm c₁) (rankOneHermitianForm c₂)
@[simp, grind =] theorem binaryDiagForm_apply {E : Type*} [CommRing E] [StarRing E]
    (c₁ c₂ : E) (u v : E × E) :
    binaryDiagForm c₁ c₂ u v = star u.1 * c₁ * v.1 + star u.2 * c₂ * v.2 := rfl
theorem isSymm_binaryDiagForm {E : Type*} [CommRing E] [StarRing E] {c₁ c₂ : E}
    (hc₁ : IsSelfAdjoint c₁) (hc₂ : IsSelfAdjoint c₂) : (binaryDiagForm c₁ c₂).IsSymm :=
  (isSymm_rankOneHermitianForm hc₁).orthSumSesq (isSymm_rankOneHermitianForm hc₂)
theorem unique_maximalNormLattice_of_subsingleton (R E : Type*) {V : Type*}
    [CommRing R] [CommRing E] [StarRing E] [AddCommGroup V] [Module R V] [Module E V]
    [Subsingleton V] {I₀ : Set E} (h0 : (0 : E) ∈ I₀) (h : V →ₗ⋆[E] V →ₗ[E] E) :
    ∀ L : Submodule R V, IsMaximalNormLattice R E I₀ h L ↔ L = ⊥ :=
  (unique_maximalNormLattice_of_normSubmodule (isFullLattice_bot_of_subsingleton R E)
    (Set.ext fun v ↦ by
      rw [Subsingleton.elim v 0]
      simp [h0])).2
theorem isAnisotropicHermitian_rankOneHermitianForm {E : Type*} [Field E] [StarRing E] {c : E}
    (hsa : IsSelfAdjoint c) (hc : c ≠ 0) : IsAnisotropicHermitian (rankOneHermitianForm c) := by
  refine ⟨isSymm_rankOneHermitianForm hsa, fun x hx ↦ ?_⟩
  rcases mul_eq_zero.mp hx with hsc | hx0
  · exact star_eq_zero.mp ((mul_eq_zero.mp hsc).resolve_right hc)
  · exact hx0
@[simp] theorem isAnisotropicHermitian_rankOneHermitianForm_iff {E : Type*} [Field E] [StarRing E]
    {c : E} : IsAnisotropicHermitian (rankOneHermitianForm c) ↔ IsSelfAdjoint c ∧ c ≠ 0 := by
  refine ⟨fun ⟨hsymm, haniso⟩ ↦ ⟨?_, fun hc0 ↦ ?_⟩,
    fun ⟨hsa, hc⟩ ↦ isAnisotropicHermitian_rankOneHermitianForm hsa hc⟩
  · simpa [rankOneHermitianForm_apply, starRingEnd_apply, isSelfAdjoint_iff] using hsymm.eq 1 1
  · subst hc0
    exact one_ne_zero (haniso 1 (by simp))

section RankOneDVR
variable {R E : Type*} [CommRing R] [IsDomain R] [StarRing R] [IsDiscreteValuationRing R]
  [Field E] [StarRing E] [Algebra R E] [IsFractionRing R E] [StarModule R E]
theorem normBallSet_rankOneHermitianForm_eq {c : E} (hc : c ≠ 0) (m : ℤ) :
    normBallSet (dvrValBall R E m) (rankOneHermitianForm c) =
      (dvrFracIdeal R E ((m - dvrOrd R E c + 1) / 2) : Set E) := by
  ext x
  rw [mem_normBallSet_iff, mem_dvrValBall_iff, SetLike.mem_coe, mem_dvrFracIdeal_iff,
    rankOneHermitianForm_apply]
  by_cases hx : x = 0
  · simp [hx]
  · rw [dvrAddVal_mul, dvrAddVal_mul, dvrAddVal_star, dvrAddVal_of_ne_zero hx,
      dvrAddVal_of_ne_zero hc, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe,
      WithTop.coe_le_coe]
    omega
theorem isNormBounded_dvrFracIdeal_rankOne {c : E} (hc : c ≠ 0) (m : ℤ) :
    IsNormBounded (dvrValBall R E m) (rankOneHermitianForm c)
      (dvrFracIdeal R E ((m - dvrOrd R E c + 1) / 2)) := by
  rw [isNormBounded_iff_subset_normBallSet, normBallSet_rankOneHermitianForm_eq hc m]
theorem isMaximalNormLattice_rankOne {c : E} (hc : c ≠ 0) (m : ℤ) :
    IsMaximalNormLattice R E (dvrValBall R E m) (rankOneHermitianForm c)
      (dvrFracIdeal R E ((m - dvrOrd R E c + 1) / 2)) :=
  isMaximalNormLattice_of_coe_eq_normBallSet (isFullLattice_dvrFracIdeal _)
    (normBallSet_rankOneHermitianForm_eq hc m).symm
/-- **Rank-One Maximal Lattice Uniqueness** (`\label{thm:anisotropic-rank-zero-one-uniqueness}`). -/
theorem unique_maximalNormLattice_rankOne {c : E} (hc : c ≠ 0) (m : ℤ) :
    ∀ L : Submodule R E,
      IsMaximalNormLattice R E (dvrValBall R E m) (rankOneHermitianForm c) L ↔
        L = dvrFracIdeal R E ((m - dvrOrd R E c + 1) / 2) :=
  (unique_maximalNormLattice_of_normSubmodule (isFullLattice_dvrFracIdeal _)
    (normBallSet_rankOneHermitianForm_eq hc m).symm).2
theorem unique_maximalNormLattice_rankOne_integral {c : E} (hc : c ≠ 0) :
    ∀ L : Submodule R E,
      IsMaximalNormLattice R E (Set.range (algebraMap R E)) (rankOneHermitianForm c) L ↔
        L = dvrFracIdeal R E ((1 - dvrOrd R E c) / 2) := fun L ↦ by
  rw [← dvrValBall_zero_eq_range_algebraMap (R := R) (E := E),
    unique_maximalNormLattice_rankOne hc 0, zero_sub, neg_add_eq_sub]
theorem existsUnique_maximalNormLattice_of_finrank_eq_one {V : Type*} [AddCommGroup V]
    [Module R V] [Module E V] [IsScalarTower R E V] [FiniteDimensional E V]
    (hdim : Module.finrank E V = 1) {h : V →ₗ⋆[E] V →ₗ[E] E}
    (haniso : IsAnisotropicHermitian h) (m : ℤ) :
    ∃! L : Submodule R V, IsMaximalNormLattice R E (dvrValBall R E m) h L := by
  let b : Module.Basis (Fin 1) E V := (Module.finBasis E V).reindex (finCongr hdim)
  let v₀ : V := b 0
  have hc_ne : h v₀ v₀ ≠ 0 := fun h0 ↦ b.ne_zero 0 (haniso.2 v₀ h0)
  let φ : E ≃ₗ[E] V := (LinearEquiv.funUnique (Fin 1) E E).symm.trans b.equivFun.symm
  have hpull : ∀ x : E, h (φ x) (φ x) = rankOneHermitianForm (h v₀ v₀) x x := fun x ↦ by
    have hφ : φ x = x • v₀ := by simp [φ, v₀, Module.Basis.equivFun_symm_apply]
    rw [hφ, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul,
      smul_eq_mul, rankOneHermitianForm_apply]
    ring
  let L_max : Submodule R V :=
    (dvrFracIdeal R E ((m - dvrOrd R E (h v₀ v₀) + 1) / 2)).map (φ.restrictScalars R).toLinearMap
  have hset : (L_max : Set V) = normBallSet (dvrValBall R E m) h := by
    ext w
    refine ⟨by rintro ⟨x, hx, rfl⟩
               have hxb : x ∈ normBallSet (dvrValBall R E m) (rankOneHermitianForm (h v₀ v₀)) := by
                 rw [normBallSet_rankOneHermitianForm_eq (R := R) hc_ne m]
                 exact hx
               simpa [mem_normBallSet_iff, hpull x] using hxb,
      fun hw ↦ ⟨φ.symm w, SetLike.mem_coe.mp <| by
        rw [← normBallSet_rankOneHermitianForm_eq (R := R) hc_ne m]
        simpa [mem_normBallSet_iff, ← hpull, φ.apply_symm_apply] using hw,
        φ.apply_symm_apply w⟩⟩
  have huniq := (unique_maximalNormLattice_of_normSubmodule
    ((isFullLattice_dvrFracIdeal _).map_linearEquiv φ) hset).2
  exact ⟨L_max, (huniq L_max).mpr rfl, fun L hL ↦ (huniq L).mp hL⟩
end RankOneDVR

/-- Characteristic-free orthogonal diagonalization
(`\label{thm:anisotropic-schwarz-uniqueness}`). -/
theorem IsAnisotropicHermitian.exists_orthogonal_basis {E : Type*} [Field E] [StarRing E] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V],
      Module.finrank E V = n → ∀ {h : V →ₗ⋆[E] V →ₗ[E] E}, IsAnisotropicHermitian h →
        ∃ b : Module.Basis (Fin n) E V,
          (∀ i j : Fin n, i ≠ j → h (b i) (b j) = 0) ∧ ∀ i : Fin n, h (b i) (b i) ≠ 0
  | 0, V, _, _, _, hdim, _, _ => by
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      exact ⟨Module.Basis.empty V, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, V, _, _, _, hdim, h, haniso => by
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank E V)
      obtain ⟨e₀, he₀⟩ := exists_ne (0 : V)
      have hdiag₀ : h e₀ e₀ ≠ 0 := fun h0 ↦ he₀ (haniso.2 e₀ h0)
      let U : Submodule E V := Submodule.span E {e₀}
      let W : Submodule E V := U.orthogonalBilin h
      have hdisj : Disjoint U W := Submodule.disjoint_def.mpr fun x hxU hxW ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxU
        have hax : h e₀ (a • e₀) = 0 := hxW e₀ (Submodule.subset_span rfl)
        rw [map_smul, smul_eq_mul] at hax
        simp [(mul_eq_zero.mp hax).resolve_right hdiag₀]
      have hcompl : IsCompl U W := ⟨hdisj, codisjoint_iff_le_sup.mpr fun v _ ↦ by
        let a : E := (h e₀ e₀)⁻¹ * h e₀ v
        have hwW : v - a • e₀ ∈ W := fun u hu ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
          rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_sub, map_smul, starRingEnd_apply,
            smul_eq_mul, smul_eq_mul]
          have hc0 : h e₀ v - a * h e₀ e₀ = 0 := by
            simp only [a]
            rw [mul_assoc, mul_comm (h e₀ v) (h e₀ e₀), ← mul_assoc, inv_mul_cancel₀ hdiag₀,
              one_mul, sub_self]
          rw [hc0, mul_zero]
        exact (add_sub_cancel (a • e₀) v) ▸
          Submodule.add_mem_sup (Submodule.smul_mem U a (Submodule.subset_span rfl)) hwW⟩
      have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim,
        finrank_span_singleton he₀] at hsum_dim
      let hW : W →ₗ⋆[E] W →ₗ[E] E := (h.comp W.subtype).compl₂ W.subtype
      obtain ⟨bW, horthW, hnzW⟩ := IsAnisotropicHermitian.exists_orthogonal_basis n (by omega)
        (h := hW) ⟨⟨fun x y ↦ haniso.1.eq (x : V) (y : V)⟩,
          fun w hw ↦ Subtype.ext (haniso.2 (w : V) hw)⟩
      let v : Fin (n + 1) → V := Fin.cons e₀ (fun j ↦ (bW j : V))
      have hspan_v : ⊤ ≤ Submodule.span E (Set.range v) := fun x _ ↦ by
        obtain ⟨u, hu, w, hw, rfl⟩ :=
          Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ (Submodule.mem_top : x ∈ ⊤))
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
        have hmap := Submodule.mem_map_of_mem (f := W.subtype)
          (bW.span_eq.symm ▸ Submodule.mem_top : (⟨w, hw⟩ : W) ∈ Submodule.span E (Set.range bW))
        rw [LinearMap.map_span] at hmap
        have hwV : w ∈ Submodule.span E (Set.range v) := by
          refine Submodule.span_mono ?_ hmap
          rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
          exact ⟨j.succ, Fin.cons_succ _ _ j⟩
        exact Submodule.add_mem _
          (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, Fin.cons_zero _ _⟩)) hwV
      have hli_v : LinearIndependent E v := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
        have hsplit : c 0 • e₀ + ∑ j : Fin n, c j.succ • (bW j : V) = 0 := by
          simpa [Fin.sum_univ_succ, v] using hc
        have hc0_W : c 0 • e₀ ∈ W := eq_neg_of_add_eq_zero_left hsplit ▸
          W.neg_mem (W.sum_mem fun j _ ↦ W.smul_mem (c j.succ) (bW j).2)
        have hc0 : c 0 = 0 := (smul_eq_zero.mp (Submodule.disjoint_def.mp hdisj _
          (Submodule.smul_mem U (c 0) (Submodule.subset_span rfl)) hc0_W)).resolve_right he₀
        have hsumW : ∑ j : Fin n, c j.succ • bW j = 0 := Subtype.ext <| by
          push_cast
          simpa [hc0] using hsplit
        exact Fin.cases hc0
          (Fintype.linearIndependent_iff.mp bW.linearIndependent (fun j ↦ c j.succ) hsumW)
      let bV : Module.Basis (Fin (n + 1)) E V := Module.Basis.mk hli_v hspan_v
      have hcoe : (bV : Fin (n + 1) → V) = v := Module.Basis.coe_mk hli_v hspan_v
      refine ⟨bV, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · rw [hcoe]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact absurd rfl hij
          · simpa [v] using (bW j').2 e₀ (Submodule.subset_span rfl)
        · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · have hsym := haniso.1.eq e₀ (bW i' : V)
            rw [(bW i').2 e₀ (Submodule.subset_span rfl), map_zero] at hsym
            simpa [v] using hsym.symm
          · simpa [v, hW] using horthW i' j' (fun heq ↦ hij (congrArg Fin.succ heq))
      · rw [hcoe]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simpa [v] using hdiag₀
        · simpa [v, hW] using hnzW i'
/-- **Nonarchimedean Cauchy--Schwarz Valuation Inequality**
(`\label{def:anisotropic-schwarz-valuation}`). -/
def HasValuationSchwarz (R E : Type*) {V : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field E] [StarRing E] [Algebra R E] [IsFractionRing R E]
    [AddCommGroup V] [Module E V] (h : V →ₗ⋆[E] V →ₗ[E] E) : Prop :=
  ∀ x y : V, dvrAddVal R E (h x x) + dvrAddVal R E (h y y) ≤ dvrAddVal R E (h x y * star (h x y))
theorem hasValuationSchwarz_of_subsingleton (R E : Type*) {V : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field E] [StarRing E] [Algebra R E] [IsFractionRing R E]
    [AddCommGroup V] [Module E V] [Subsingleton V] (h : V →ₗ⋆[E] V →ₗ[E] E) :
    HasValuationSchwarz R E h := fun x y ↦ by
  rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
  simp

section SchwarzSubmodule
variable {R E V : Type*} [CommRing R] [IsDomain R] [StarRing R] [IsDiscreteValuationRing R]
  [Field E] [StarRing E] [Algebra R E] [IsFractionRing R E] [StarModule R E]
  [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
private theorem dvrAddVal_rankOne_norm_mul (c x y : E) :
    dvrAddVal R E ((star x * c * y) * star (star x * c * y)) =
      dvrAddVal R E (star x * c * x) + dvrAddVal R E (star y * c * y) := by
  have hident : (star x * c * y) * star (star x * c * y) =
      (star x * c * x) * (star y * star c * y) := by
    simp only [star_mul, star_star]
    ring
  rw [hident, dvrAddVal_mul (star x * c * x), dvrAddVal_mul (star y * star c) y,
    dvrAddVal_mul (star y) (star c), dvrAddVal_star c, ← dvrAddVal_mul (star y) c,
    ← dvrAddVal_mul (star y * c) y]
theorem hasValuationSchwarz_rankOneHermitianForm (c : E) :
    HasValuationSchwarz R E (rankOneHermitianForm c) :=
  fun x y ↦ le_of_eq (dvrAddVal_rankOne_norm_mul c x y).symm
private theorem le_of_twice_le_withTop_int {m : ℤ} {u : WithTop ℤ}
    (h : (m : WithTop ℤ) + (m : WithTop ℤ) ≤ u + u) : (m : WithTop ℤ) ≤ u := by
  cases u with
  | top => exact le_top
  | coe k =>
    rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at h
    exact WithTop.coe_le_coe.mpr (by omega)
variable (R E) in
/-- Norm-ball `R`-submodule `Λ_m(V, h)` (`\label{def:anisotropic-schwarz-valuation}`). -/
noncomputable def schwarzNormLattice (m : ℤ) (h : V →ₗ⋆[E] V →ₗ[E] E) (hsymm : h.IsSymm)
    (hschwarz : HasValuationSchwarz R E h) : Submodule R V where
  carrier := normBallSet (dvrValBall R E m) h
  zero_mem' := by simp
  smul_mem' r {x} hx := by
    rw [mem_normBallSet_iff, mem_dvrValBall_iff] at hx ⊢
    have hsmul : r • x = (algebraMap R E r) • x := (algebraMap_smul E r x).symm
    rw [hsmul, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply,
      smul_eq_mul, smul_eq_mul, dvrAddVal_mul, dvrAddVal_mul, dvrAddVal_star]
    have hr := (nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R) (E := E)).mpr ⟨r, rfl⟩
    exact (by simp : (m : WithTop ℤ) ≤ 0 + (0 + (m : WithTop ℤ))).trans
      (add_le_add hr (add_le_add hr hx))
  add_mem' {x y} hx hy := by
    rw [mem_normBallSet_iff, mem_dvrValBall_iff] at hx hy ⊢
    have hexpand : h (x + y) (x + y) = (h x x + h y y) + (h x y + star (h x y)) := by
      have hyx : h y x = star (h x y) := (hsymm.eq x y).symm
      simp only [map_add, LinearMap.add_apply, hyx]
      ring
    have hxy := le_of_twice_le_withTop_int
      ((add_le_add hx hy).trans ((hschwarz x y).trans (by rw [dvrAddVal_mul, dvrAddVal_star])))
    have hsxy : (m : WithTop ℤ) ≤ dvrAddVal R E (star (h x y)) := by rwa [dvrAddVal_star]
    rw [hexpand]
    exact (le_min ((le_min hx hy).trans (dvrAddVal_add _ _))
      ((le_min hxy hsxy).trans (dvrAddVal_add _ _))).trans (dvrAddVal_add _ _)
@[scoped simp, grind =] theorem mem_schwarzNormLattice_iff {m : ℤ} {h : V →ₗ⋆[E] V →ₗ[E] E}
    {hsymm : h.IsSymm} {hschwarz : HasValuationSchwarz R E h} {v : V} :
    v ∈ schwarzNormLattice R E m h hsymm hschwarz ↔
      (m : WithTop ℤ) ≤ dvrAddVal R E (h v v) := Iff.rfl
theorem isFullLattice_schwarzNormLattice [FiniteDimensional E V] (m : ℤ)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (haniso : IsAnisotropicHermitian h)
    (hschwarz : HasValuationSchwarz R E h) :
    IsFullLattice R E (schwarzNormLattice R E m h haniso.1 hschwarz) := by
  have hspan : Submodule.span E (schwarzNormLattice R E m h haniso.1 hschwarz : Set V) = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ by
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
      have hπ_ne : algebraMap R E ϖ ≠ 0 := fun h0 ↦
        hϖ.ne_zero (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
      by_cases hv0 : h v v = 0
      · exact Submodule.subset_span (mem_schwarzNormLattice_iff.mpr (by simp [hv0]))
      · let k := dvrOrd R E (h v v)
        let N : ℤ := max 0 (m - k)
        let c : E := (algebraMap R E ϖ) ^ N
        have hcv_mem : c • v ∈ schwarzNormLattice R E m h haniso.1 hschwarz := by
          rw [mem_schwarzNormLattice_iff, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
            starRingEnd_apply, smul_eq_mul, smul_eq_mul, dvrAddVal_mul, dvrAddVal_mul,
            dvrAddVal_star, dvrAddVal_zpow_of_irreducible hϖ N, dvrAddVal_of_ne_zero hv0,
            ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
          change m ≤ N + (N + k)
          omega
        exact (inv_smul_smul₀ (zpow_ne_zero N hπ_ne) v) ▸
          Submodule.smul_mem _ c⁻¹ (Submodule.subset_span hcv_mem)
  obtain ⟨b, horth, hnz⟩ := haniso.exists_orthogonal_basis (Module.finrank E V) rfl
  let f_i : ∀ i, E →ₗ[R] V := fun i ↦ (LinearMap.toSpanSingleton E V (b i)).restrictScalars R
  let N_fam : Fin (Module.finrank E V) → Submodule R V :=
    fun i ↦ (dvrFracIdeal R E ((m - dvrOrd R E (h (b i) (b i)) + 1) / 2)).map (f_i i)
  let B_sup : Submodule R V := iSup N_fam
  have hB_fg : B_sup.FG := Submodule.fg_iSup N_fam fun i ↦ (isFullLattice_dvrFracIdeal _).1.map _
  have hle_B : schwarzNormLattice R E m h haniso.1 hschwarz ≤ B_sup := fun v hv ↦ by
    have hv_val : (m : WithTop ℤ) ≤ dvrAddVal R E (h v v) := mem_schwarzNormLattice_iff.mp hv
    have hcoord : ∀ i, b.repr v i ∈
        dvrFracIdeal R E ((m - dvrOrd R E (h (b i) (b i)) + 1) / 2) := fun i ↦ by
      rw [mem_dvrFracIdeal_iff]
      by_cases hai : b.repr v i = 0
      · simp [hai]
      · have hvbi : h v (b i) = star (b.repr v i) * h (b i) (b i) := by
          conv_lhs => rw [← b.sum_repr v]
          rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
          · rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul]
          · intro j _ hji
            rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, horth j i hji, smul_zero]
          · exact fun hi_abs ↦ absurd (Finset.mem_univ i) hi_abs
        have hcs := hschwarz v (b i)
        rw [hvbi, dvrAddVal_mul (star (b.repr v i) * h (b i) (b i)), dvrAddVal_star,
          dvrAddVal_mul (star (b.repr v i)), dvrAddVal_star, dvrAddVal_of_ne_zero hai,
          dvrAddVal_of_ne_zero (hnz i)] at hcs
        have hmk := (add_le_add hv_val
          (le_refl (dvrOrd R E (h (b i) (b i)) : WithTop ℤ))).trans hcs
        rw [← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hmk
        rw [dvrAddVal_of_ne_zero hai, WithTop.coe_le_coe]
        omega
    rw [← b.sum_repr v]
    exact B_sup.sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨b.repr v i, hcoord i, by simp [f_i]⟩
  have hmap_fg := (isNoetherian_def.mp (isNoetherian_of_fg_of_noetherian B_sup hB_fg)
    ((schwarzNormLattice R E m h haniso.1 hschwarz).comap B_sup.subtype)).map B_sup.subtype
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr hle_B] at hmap_fg
  exact ⟨hmap_fg, hspan⟩
theorem isMaximalNormLattice_schwarzNormLattice [FiniteDimensional E V] (m : ℤ)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (haniso : IsAnisotropicHermitian h)
    (hschwarz : HasValuationSchwarz R E h) :
    IsMaximalNormLattice R E (dvrValBall R E m) h
      (schwarzNormLattice R E m h haniso.1 hschwarz) :=
  isMaximalNormLattice_of_coe_eq_normBallSet (isFullLattice_schwarzNormLattice m haniso hschwarz)
    (Set.ext fun _ ↦ mem_schwarzNormLattice_iff)
/-- Nonarchimedean Schwarz uniqueness (`\label{thm:anisotropic-schwarz-uniqueness}`). -/
theorem unique_maximalNormLattice_of_hasValuationSchwarz [FiniteDimensional E V] (m : ℤ)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (haniso : IsAnisotropicHermitian h)
    (hschwarz : HasValuationSchwarz R E h) :
    ∀ L : Submodule R V,
      IsMaximalNormLattice R E (dvrValBall R E m) h L ↔
        L = schwarzNormLattice R E m h haniso.1 hschwarz :=
  (unique_maximalNormLattice_of_normSubmodule (isFullLattice_schwarzNormLattice m haniso hschwarz)
    (Set.ext fun _ ↦ mem_schwarzNormLattice_iff)).2
theorem unitaryIsometry_stabilizes_schwarzNormLattice [FiniteDimensional E V] (m : ℤ)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (haniso : IsAnisotropicHermitian h)
    (hschwarz : HasValuationSchwarz R E h) {g : V ≃ₗ[E] V}
    (hg : g ∈ h.unitaryIsometrySubgroup) :
    (schwarzNormLattice R E m h haniso.1 hschwarz).map (g.restrictScalars R).toLinearMap =
      schwarzNormLattice R E m h haniso.1 hschwarz :=
  unitaryIsometry_stabilizes_of_unique_maximalNormLattice
    (unique_maximalNormLattice_of_hasValuationSchwarz m haniso hschwarz) hg
end SchwarzSubmodule

theorem isAnisotropicHermitian_binaryDiagForm_iff {E : Type*} [Field E] [StarRing E]
    {c₁ c₂ : E} (hsa₁ : IsSelfAdjoint c₁) (hsa₂ : IsSelfAdjoint c₂) (hc₁ : c₁ ≠ 0) :
    IsAnisotropicHermitian (binaryDiagForm c₁ c₂) ↔
      ∀ z : E, StarAlgebra.starNorm z * c₁ + c₂ ≠ 0 := by
  refine ⟨fun haniso z hz ↦ ?_, fun hnorm ↦ ⟨isSymm_binaryDiagForm hsa₁ hsa₂, fun u hu ↦ ?_⟩⟩
  · have hiso : binaryDiagForm c₁ c₂ (z, 1) (z, 1) = 0 := by
      have hcalc : star z * c₁ * z + star (1 : E) * c₂ * 1 = StarAlgebra.starNorm z * c₁ + c₂ := by
        rw [StarAlgebra.starNorm_apply, star_one]
        ring
      exact hcalc.trans hz
    exact one_ne_zero (congrArg Prod.snd (haniso.2 (z, 1) hiso))
  · rw [binaryDiagForm_apply] at hu
    by_cases hu₂ : u.2 = 0
    · rw [hu₂, star_zero, zero_mul, zero_mul, add_zero] at hu
      exact Prod.ext ((isAnisotropicHermitian_rankOneHermitianForm hsa₁ hc₁).2 u.1 hu) hu₂
    · refine False.elim (hnorm (u.1 / u.2) ?_)
      rw [StarAlgebra.starNorm_apply, star_div₀]
      field_simp [hu₂, star_ne_zero.mpr hu₂]
      linear_combination hu
theorem isAnisotropicHermitian_binary_of_ultrametric {R E : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field E] [StarRing E] [Algebra R E] [IsFractionRing R E]
    {c₁ c₂ : E} (hsa₁ : IsSelfAdjoint c₁) (hsa₂ : IsSelfAdjoint c₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hultra : ∀ x₁ x₂ : E,
      dvrAddVal R E (star x₁ * c₁ * x₁ + star x₂ * c₂ * x₂) =
        min (dvrAddVal R E (star x₁ * c₁ * x₁)) (dvrAddVal R E (star x₂ * c₂ * x₂))) :
    IsAnisotropicHermitian (binaryDiagForm c₁ c₂) := by
  refine ⟨isSymm_binaryDiagForm hsa₁ hsa₂, fun u hu ↦ ?_⟩
  have hval := (congrArg (dvrAddVal R E) hu).symm.trans (hultra u.1 u.2)
  rw [dvrAddVal_zero] at hval
  exact Prod.ext
    ((isAnisotropicHermitian_rankOneHermitianForm hsa₁ hc₁).2 u.1
      (dvrAddVal_eq_top_iff.mp (top_le_iff.mp (hval ▸ min_le_left _ _))))
    ((isAnisotropicHermitian_rankOneHermitianForm hsa₂ hc₂).2 u.2
      (dvrAddVal_eq_top_iff.mp (top_le_iff.mp (hval ▸ min_le_right _ _))))

section BinaryDVR
variable {R E : Type*} [CommRing R] [IsDomain R] [StarRing R] [IsDiscreteValuationRing R]
  [Field E] [StarRing E] [Algebra R E] [IsFractionRing R E] [StarModule R E]
theorem hasValuationSchwarz_binary_of_ultrametric {c₁ c₂ : E}
    (hultra : ∀ x₁ x₂ : E,
      dvrAddVal R E (star x₁ * c₁ * x₁ + star x₂ * c₂ * x₂) =
        min (dvrAddVal R E (star x₁ * c₁ * x₁)) (dvrAddVal R E (star x₂ * c₂ * x₂))) :
    HasValuationSchwarz R E (binaryDiagForm c₁ c₂) := fun x y ↦ by
  simp only [binaryDiagForm_apply]
  let A₁ := star x.1 * c₁ * y.1
  let A₂ := star x.2 * c₂ * y.2
  let u₁ := dvrAddVal R E (star x.1 * c₁ * x.1)
  let u₂ := dvrAddVal R E (star x.2 * c₂ * x.2)
  let v₁ := dvrAddVal R E (star y.1 * c₁ * y.1)
  let v₂ := dvrAddVal R E (star y.2 * c₂ * y.2)
  rw [hultra x.1 x.2, hultra y.1 y.2, dvrAddVal_mul (A₁ + A₂), dvrAddVal_star]
  have hA₁ : u₁ + v₁ = dvrAddVal R E A₁ + dvrAddVal R E A₁ := by
    rw [← dvrAddVal_rankOne_norm_mul c₁ x.1 y.1, dvrAddVal_mul A₁ (star A₁), dvrAddVal_star]
  have hA₂ : u₂ + v₂ = dvrAddVal R E A₂ + dvrAddVal R E A₂ := by
    rw [← dvrAddVal_rankOne_norm_mul c₂ x.2 y.2, dvrAddVal_mul A₂ (star A₂), dvrAddVal_star]
  have hadd := dvrAddVal_add (R := R) A₁ A₂
  calc
    min u₁ u₂ + min v₁ v₂ ≤ min (u₁ + v₁) (u₂ + v₂) :=
      le_min (add_le_add (min_le_left u₁ u₂) (min_le_left v₁ v₂))
        (add_le_add (min_le_right u₁ u₂) (min_le_right v₁ v₂))
    _ = min (dvrAddVal R E A₁ + dvrAddVal R E A₁) (dvrAddVal R E A₂ + dvrAddVal R E A₂) := by
      rw [hA₁, hA₂]
    _ ≤ min (dvrAddVal R E A₁) (dvrAddVal R E A₂) +
        min (dvrAddVal R E A₁) (dvrAddVal R E A₂) := by
      rcases le_total (dvrAddVal R E A₁) (dvrAddVal R E A₂) with hle | hle
      · rw [min_eq_left hle, min_eq_left (add_le_add hle hle)]
      · rw [min_eq_right hle, min_eq_right (add_le_add hle hle)]
    _ ≤ dvrAddVal R E (A₁ + A₂) + dvrAddVal R E (A₁ + A₂) := add_le_add hadd hadd
theorem schwarzNormLattice_binary_eq_prod {c₁ c₂ : E}
    (hsa₁ : IsSelfAdjoint c₁) (hsa₂ : IsSelfAdjoint c₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hultra : ∀ x₁ x₂ : E,
      dvrAddVal R E (star x₁ * c₁ * x₁ + star x₂ * c₂ * x₂) =
        min (dvrAddVal R E (star x₁ * c₁ * x₁)) (dvrAddVal R E (star x₂ * c₂ * x₂))) (m : ℤ) :
    schwarzNormLattice R E m (binaryDiagForm c₁ c₂) (isSymm_binaryDiagForm hsa₁ hsa₂)
      (hasValuationSchwarz_binary_of_ultrametric hultra) =
      (dvrFracIdeal R E ((m - dvrOrd R E c₁ + 1) / 2)).prod
        (dvrFracIdeal R E ((m - dvrOrd R E c₂ + 1) / 2)) := by
  ext ⟨x₁, x₂⟩
  rw [mem_schwarzNormLattice_iff, binaryDiagForm_apply, hultra x₁ x₂, le_min_iff,
    Submodule.mem_prod]
  have h1 := Set.ext_iff.mp (normBallSet_rankOneHermitianForm_eq (R := R) hc₁ m) x₁
  have h2 := Set.ext_iff.mp (normBallSet_rankOneHermitianForm_eq (R := R) hc₂ m) x₂
  simp only [mem_normBallSet_iff, mem_dvrValBall_iff, rankOneHermitianForm_apply,
    SetLike.mem_coe] at h1 h2
  exact and_congr h1 h2
private theorem ultrametric_binary_of_odd_ord_add {c₁ c₂ : E} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hodd : Odd (dvrOrd R E c₁ + dvrOrd R E c₂)) (x₁ x₂ : E) :
    dvrAddVal R E (star x₁ * c₁ * x₁ + star x₂ * c₂ * x₂) =
      min (dvrAddVal R E (star x₁ * c₁ * x₁)) (dvrAddVal R E (star x₂ * c₂ * x₂)) := by
  by_cases hx₁ : x₁ = 0
  · simp [hx₁]
  · by_cases hx₂ : x₂ = 0
    · simp [hx₂]
    · refine AddValuation.map_add_of_distinct_val (dvrAddVal R E) ?_
      rw [dvrAddVal_mul (star x₁ * c₁) x₁, dvrAddVal_mul (star x₁) c₁, dvrAddVal_star,
        dvrAddVal_of_ne_zero hx₁, dvrAddVal_of_ne_zero hc₁, dvrAddVal_mul (star x₂ * c₂) x₂,
        dvrAddVal_mul (star x₂) c₂, dvrAddVal_star, dvrAddVal_of_ne_zero hx₂,
        dvrAddVal_of_ne_zero hc₂, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
        ← WithTop.coe_add, ne_eq, WithTop.coe_inj]
      obtain ⟨t, ht⟩ := hodd
      omega
theorem isAnisotropicHermitian_binary_of_odd_ord_add {c₁ c₂ : E}
    (hsa₁ : IsSelfAdjoint c₁) (hsa₂ : IsSelfAdjoint c₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hodd : Odd (dvrOrd R E c₁ + dvrOrd R E c₂)) :
    IsAnisotropicHermitian (binaryDiagForm c₁ c₂) :=
  isAnisotropicHermitian_binary_of_ultrametric hsa₁ hsa₂ hc₁ hc₂
    (ultrametric_binary_of_odd_ord_add hc₁ hc₂ hodd)
theorem hasValuationSchwarz_binary_of_odd_ord_add {c₁ c₂ : E} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hodd : Odd (dvrOrd R E c₁ + dvrOrd R E c₂)) :
    HasValuationSchwarz R E (binaryDiagForm c₁ c₂) :=
  hasValuationSchwarz_binary_of_ultrametric (ultrametric_binary_of_odd_ord_add hc₁ hc₂ hodd)
/-- **Parity-Separated Binary Uniqueness** (`\label{thm:anisotropic-binary-uniqueness}`). -/
theorem unique_maximalNormLattice_binary_of_odd_ord_add {c₁ c₂ : E}
    (hsa₁ : IsSelfAdjoint c₁) (hsa₂ : IsSelfAdjoint c₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hodd : Odd (dvrOrd R E c₁ + dvrOrd R E c₂)) (m : ℤ) :
    ∀ L : Submodule R (E × E),
      IsMaximalNormLattice R E (dvrValBall R E m) (binaryDiagForm c₁ c₂) L ↔
        L = (dvrFracIdeal R E ((m - dvrOrd R E c₁ + 1) / 2)).prod
          (dvrFracIdeal R E ((m - dvrOrd R E c₂ + 1) / 2)) := fun L ↦ by
  have hultra := ultrametric_binary_of_odd_ord_add (R := R) hc₁ hc₂ hodd
  rw [unique_maximalNormLattice_of_hasValuationSchwarz m
    (isAnisotropicHermitian_binary_of_ultrametric hsa₁ hsa₂ hc₁ hc₂ hultra)
    (hasValuationSchwarz_binary_of_ultrametric hultra),
    schwarzNormLattice_binary_eq_prod hsa₁ hsa₂ hc₁ hc₂ hultra m]
/-- **Residue-Anisotropic Unramified Binary Uniqueness**
(`\label{thm:anisotropic-binary-uniqueness}`). -/
theorem unique_maximalNormLattice_binary_of_unit_norm_sum {c₁ c₂ : E}
    (hsa₁ : IsSelfAdjoint c₁) (hsa₂ : IsSelfAdjoint c₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hord₁ : dvrOrd R E c₁ = 0) (hord₂ : dvrOrd R E c₂ = 0)
    (hres : ∀ u : R, IsUnit u → dvrAddVal R E (algebraMap R E (star u * u) * c₁ + c₂) = 0)
    (m : ℤ) :
    ∀ L : Submodule R (E × E),
      IsMaximalNormLattice R E (dvrValBall R E m) (binaryDiagForm c₁ c₂) L ↔
        L = (dvrFracIdeal R E ((m + 1) / 2)).prod (dvrFracIdeal R E ((m + 1) / 2)) := by
  have hultra : ∀ x₁ x₂ : E, dvrAddVal R E (star x₁ * c₁ * x₁ + star x₂ * c₂ * x₂) =
      min (dvrAddVal R E (star x₁ * c₁ * x₁)) (dvrAddVal R E (star x₂ * c₂ * x₂)) :=
    fun x₁ x₂ ↦ by
      by_cases hx₁ : x₁ = 0
      · simp [hx₁]
      · by_cases hx₂ : x₂ = 0
        · simp [hx₂]
        · by_cases hdist :
            dvrAddVal R E (star x₁ * c₁ * x₁) ≠ dvrAddVal R E (star x₂ * c₂ * x₂)
          · exact AddValuation.map_add_of_distinct_val (dvrAddVal R E) hdist
          · push Not at hdist
            have hord_eq : dvrOrd R E x₁ = dvrOrd R E x₂ := by
              have hcalc := hdist
              rw [dvrAddVal_mul (star x₁ * c₁) x₁, dvrAddVal_mul (star x₁) c₁, dvrAddVal_star,
                dvrAddVal_of_ne_zero hx₁, dvrAddVal_of_ne_zero hc₁, hord₁,
                dvrAddVal_mul (star x₂ * c₂) x₂, dvrAddVal_mul (star x₂) c₂, dvrAddVal_star,
                dvrAddVal_of_ne_zero hx₂, dvrAddVal_of_ne_zero hc₂, hord₂,
                ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
                WithTop.coe_inj] at hcalc
              omega
            have hquot_val : dvrAddVal R E (x₁ * x₂⁻¹) = 0 := by
              rw [← zpow_neg_one, dvrAddVal_mul, dvrAddVal_of_ne_zero hx₁,
                dvrAddVal_zpow hx₂ (-1), ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj]
              omega
            obtain ⟨u, hu, hu_eq⟩ := dvrAddVal_eq_zero_iff_exists_isUnit.mp hquot_val
            have hx₁_eq : x₁ = algebraMap R E u * x₂ :=
              (by rw [mul_assoc, inv_mul_cancel₀ hx₂, mul_one] : x₁ = (x₁ * x₂⁻¹) * x₂).trans
                (by rw [hu_eq])
            have hfactor : star x₁ * c₁ * x₁ + star x₂ * c₂ * x₂ =
                (star x₂ * x₂) * (algebraMap R E (star u * u) * c₁ + c₂) := by
              rw [hx₁_eq, map_mul, algebraMap_star_comm, star_mul]
              ring
            rw [min_eq_right (le_of_eq hdist.symm), hfactor, dvrAddVal_mul, hres u hu, add_zero,
              dvrAddVal_mul (star x₂) x₂]
            symm
            rw [dvrAddVal_mul (star x₂ * c₂) x₂, dvrAddVal_mul (star x₂) c₂,
              dvrAddVal_of_ne_zero hc₂, hord₂, WithTop.coe_zero, add_zero]
  intro L
  rw [unique_maximalNormLattice_of_hasValuationSchwarz m
    (isAnisotropicHermitian_binary_of_ultrametric hsa₁ hsa₂ hc₁ hc₂ hultra)
    (hasValuationSchwarz_binary_of_ultrametric hultra),
    schwarzNormLattice_binary_eq_prod hsa₁ hsa₂ hc₁ hc₂ hultra m, hord₁, hord₂, sub_zero]
end BinaryDVR
/-! ### Part 6: Isotropic Hyperbolic Plane Non-Uniqueness and Concrete Involutive DVR Witnesses -/
/-- Standard Hermitian hyperbolic plane form `H_E` (`\label{def:anisotropic-hyperbolic-plane}`). -/
def hermitianHyperbolicForm (E : Type*) [CommRing E] [StarRing E] :
    (E × E) →ₗ⋆[E] (E × E) →ₗ[E] E :=
  LinearMap.mk₂'ₛₗ (starRingEnd E) (RingHom.id E) (fun u v ↦ star u.1 * v.2 + star u.2 * v.1)
    (fun _ _ _ ↦ by
      rw [Prod.fst_add, Prod.snd_add, star_add, star_add, add_mul, add_mul, add_add_add_comm])
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, star_mul, starRingEnd_apply]
      ring)
    (fun _ _ _ ↦ by rw [Prod.fst_add, Prod.snd_add, mul_add, mul_add, add_add_add_comm])
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_left_comm,
        mul_add])
@[simp, grind =] theorem hermitianHyperbolicForm_apply {E : Type*} [CommRing E] [StarRing E]
    (u v : E × E) : hermitianHyperbolicForm E u v = star u.1 * v.2 + star u.2 * v.1 := rfl
theorem isSymm_hermitianHyperbolicForm (E : Type*) [CommRing E] [StarRing E] :
    (hermitianHyperbolicForm E).IsSymm where
  eq u v := by
    simp only [hermitianHyperbolicForm_apply, starRingEnd_apply, star_add, star_mul, star_star]
    ring
theorem not_isAnisotropicHermitian_hermitianHyperbolicForm (E : Type*) [CommRing E] [StarRing E]
    [Nontrivial E] : ¬ IsAnisotropicHermitian (hermitianHyperbolicForm E) :=
  fun haniso ↦ one_ne_zero (congrArg Prod.fst (haniso.2 (1, 0) (by simp)))
/-- Hyperbolic scaling `(x, y) ↦ (a * x, a⁻¹ * y)` (`\label{def:anisotropic-hyperbolic-plane}`). -/
def hyperbolicScaleEquiv {E : Type*} [CommRing E] (a : Eˣ) : (E × E) ≃ₗ[E] (E × E) where
  toFun u := ((a : E) * u.1, (↑a⁻¹ : E) * u.2)
  invFun u := ((↑a⁻¹ : E) * u.1, (a : E) * u.2)
  map_add' _ _ := Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' _ _ := Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)
  left_inv u := Prod.ext (Units.inv_mul_cancel_left a u.1) (Units.mul_inv_cancel_left a u.2)
  right_inv u := Prod.ext (Units.mul_inv_cancel_left a u.1) (Units.inv_mul_cancel_left a u.2)
@[simp, grind =] theorem hyperbolicScaleEquiv_apply {E : Type*} [CommRing E] (a : Eˣ)
    (u : E × E) : hyperbolicScaleEquiv a u = ((a : E) * u.1, (↑a⁻¹ : E) * u.2) := rfl
theorem hyperbolicScaleEquiv_mem_unitaryIsometrySubgroup {E : Type*} [CommRing E] [StarRing E]
    {a : Eˣ} (ha : IsSelfAdjoint (a : E)) :
    hyperbolicScaleEquiv a ∈ (hermitianHyperbolicForm E).unitaryIsometrySubgroup := fun u v ↦ by
  have hainv : star (↑a⁻¹ : E) = (↑a⁻¹ : E) := by
    have hmul : star (↑a⁻¹ : E) * (a : E) = 1 := by
      rw [← ha.star_eq, ← star_mul, Units.mul_inv, star_one]
    calc
      star (↑a⁻¹ : E) = star (↑a⁻¹ : E) * ((a : E) * (↑a⁻¹ : E)) := by rw [Units.mul_inv, mul_one]
      _ = (star (↑a⁻¹ : E) * (a : E)) * (↑a⁻¹ : E) := by ring
      _ = (↑a⁻¹ : E) := by rw [hmul, one_mul]
  simp only [hermitianHyperbolicForm_apply, hyperbolicScaleEquiv_apply, star_mul, ha.star_eq,
    hainv]
  calc
    star u.1 * (a : E) * ((↑a⁻¹ : E) * v.2) + star u.2 * (↑a⁻¹ : E) * ((a : E) * v.1) =
        ((a : E) * (↑a⁻¹ : E)) * (star u.1 * v.2) +
          ((↑a⁻¹ : E) * (a : E)) * (star u.2 * v.1) := by ring
    _ = star u.1 * v.2 + star u.2 * v.1 := by rw [Units.mul_inv, Units.inv_mul, one_mul, one_mul]

section HyperbolicLatticeBase
variable {R E : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
variable (R E) in
/-- Hyperbolic fractional lattice `ϖ^n R × ϖ^{-n} R` (`\label{def:anisotropic-hyperbolic-plane}`).
-/
noncomputable def hyperbolicMaximalLattice (n : ℤ) : Submodule R (E × E) :=
  (dvrFracIdeal R E n).prod (dvrFracIdeal R E (-n))
@[scoped simp, grind =] theorem mem_hyperbolicMaximalLattice_iff {n : ℤ} {u : E × E} :
    u ∈ hyperbolicMaximalLattice R E n ↔
      (n : WithTop ℤ) ≤ dvrAddVal R E u.1 ∧ ((-n : ℤ) : WithTop ℤ) ≤ dvrAddVal R E u.2 := by
  simp [hyperbolicMaximalLattice, Submodule.mem_prod]
theorem isFullLattice_hyperbolicMaximalLattice (n : ℤ) :
    IsFullLattice R E (hyperbolicMaximalLattice R E n) :=
  (isFullLattice_dvrFracIdeal n).prod (isFullLattice_dvrFracIdeal (-n))
private theorem map_hyperbolicMaximalLattice_zero {ϖ : R} (hϖ : Irreducible ϖ) (n : ℤ) :
    let hπ_ne : (algebraMap R E ϖ) ^ n ≠ 0 := zpow_ne_zero n fun h0 ↦
      hϖ.ne_zero (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
    (hyperbolicMaximalLattice R E 0).map
      ((hyperbolicScaleEquiv (Units.mk0 ((algebraMap R E ϖ) ^ n) hπ_ne)).restrictScalars
        R).toLinearMap = hyperbolicMaximalLattice R E n := by
  intro hπ_ne
  let a : Eˣ := Units.mk0 ((algebraMap R E ϖ) ^ n) hπ_ne
  have ha_val : dvrAddVal R E (a : E) = (n : WithTop ℤ) := dvrAddVal_zpow_of_irreducible hϖ n
  have hainv_val : dvrAddVal R E (↑a⁻¹ : E) = ((-n : ℤ) : WithTop ℤ) :=
    (congrArg (dvrAddVal R E) (by simp [a, zpow_neg])).trans (dvrAddVal_zpow_of_irreducible hϖ (-n))
  ext ⟨x, y⟩
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply]
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨⟨x₀, y₀⟩, hmem₀, heq⟩
    rw [mem_hyperbolicMaximalLattice_iff, neg_zero] at hmem₀
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [mem_hyperbolicMaximalLattice_iff, dvrAddVal_mul, dvrAddVal_mul, ha_val, hainv_val]
    exact ⟨by simpa using add_le_add (le_refl (n : WithTop ℤ)) hmem₀.1,
      by simpa using add_le_add (le_refl ((-n : ℤ) : WithTop ℤ)) hmem₀.2⟩
  · rw [mem_hyperbolicMaximalLattice_iff] at hmem
    refine ⟨((↑a⁻¹ : E) * x, (a : E) * y), ?_,
      Prod.ext (Units.mul_inv_cancel_left a x) (Units.inv_mul_cancel_left a y)⟩
    rw [mem_hyperbolicMaximalLattice_iff, neg_zero, dvrAddVal_mul, dvrAddVal_mul, hainv_val,
      ha_val]
    have h0₁ : ((0 : ℤ) : WithTop ℤ) = ((-n : ℤ) : WithTop ℤ) + (n : WithTop ℤ) := by
      rw [← WithTop.coe_add, neg_add_cancel]
    have h0₂ : ((0 : ℤ) : WithTop ℤ) = (n : WithTop ℤ) + ((-n : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add, add_neg_cancel]
    exact ⟨h0₁.trans_le (add_le_add (le_refl _) hmem.1),
      h0₂.trans_le (add_le_add (le_refl _) hmem.2)⟩
theorem hyperbolicMaximalLattice_injective :
    Function.Injective (hyperbolicMaximalLattice R E) := fun m n hmn ↦ by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm_mem : ((algebraMap R E ϖ) ^ m, (0 : E)) ∈ hyperbolicMaximalLattice R E m := by
    rw [mem_hyperbolicMaximalLattice_iff, dvrAddVal_zpow_of_irreducible hϖ m, dvrAddVal_zero]
    exact ⟨le_refl _, le_top⟩
  have hn_mem : ((algebraMap R E ϖ) ^ n, (0 : E)) ∈ hyperbolicMaximalLattice R E n := by
    rw [mem_hyperbolicMaximalLattice_iff, dvrAddVal_zpow_of_irreducible hϖ n, dvrAddVal_zero]
    exact ⟨le_refl _, le_top⟩
  rw [hmn, mem_hyperbolicMaximalLattice_iff, dvrAddVal_zpow_of_irreducible hϖ m] at hm_mem
  rw [← hmn, mem_hyperbolicMaximalLattice_iff, dvrAddVal_zpow_of_irreducible hϖ n] at hn_mem
  have hmn1 := WithTop.coe_le_coe.mp hm_mem.1
  have hmn2 := WithTop.coe_le_coe.mp hn_mem.1
  omega
theorem hyperbolicMaximalLattice_zero_ne_one :
    hyperbolicMaximalLattice R E 0 ≠ hyperbolicMaximalLattice R E 1 :=
  fun h ↦ zero_ne_one (hyperbolicMaximalLattice_injective h)

section HyperbolicLatticeStar
variable [StarRing R] [StarRing E] [StarModule R E]
theorem isNormBounded_hyperbolicMaximalLattice (n : ℤ) :
    IsNormBounded (Set.range (algebraMap R E)) (hermitianHyperbolicForm E)
      (hyperbolicMaximalLattice R E n) := by
  rintro ⟨x, y⟩ hxy_mem
  rw [mem_hyperbolicMaximalLattice_iff] at hxy_mem
  rw [← dvrValBall_zero_eq_range_algebraMap (R := R) (E := E), mem_dvrValBall_iff,
    hermitianHyperbolicForm_apply]
  have hxy : (0 : WithTop ℤ) ≤ dvrAddVal R E (star x * y) := by
    rw [dvrAddVal_mul, dvrAddVal_star]
    have h0 : (0 : WithTop ℤ) = (n : WithTop ℤ) + ((-n : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
    exact h0.trans_le (add_le_add hxy_mem.1 hxy_mem.2)
  have hyx : (0 : WithTop ℤ) ≤ dvrAddVal R E (star y * x) := by
    have hst : star (star x * y) = star y * x := by rw [star_mul, star_star, mul_comm]
    rwa [← hst, dvrAddVal_star]
  exact (le_min hxy hyx).trans (dvrAddVal_add _ _)
theorem exists_unitaryIsometry_map_hyperbolicMaximalLattice {ϖ : R} (hϖ : Irreducible ϖ)
    (hϖ_sa : IsSelfAdjoint ϖ) (n : ℤ) :
    ∃ g ∈ (hermitianHyperbolicForm E).unitaryIsometrySubgroup,
      (hyperbolicMaximalLattice R E 0).map (g.restrictScalars R).toLinearMap =
        hyperbolicMaximalLattice R E n := by
  have hπn_ne : (algebraMap R E ϖ) ^ n ≠ 0 :=
    zpow_ne_zero n fun h0 ↦ hϖ.ne_zero (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
  let a : Eˣ := Units.mk0 ((algebraMap R E ϖ) ^ n) hπn_ne
  have ha_sa : IsSelfAdjoint (a : E) := by
    rw [isSelfAdjoint_iff]
    change star ((algebraMap R E ϖ) ^ n) = (algebraMap R E ϖ) ^ n
    rw [← starRingEnd_apply, map_zpow₀, starRingEnd_apply,
      (IsSelfAdjoint.algebraMap E hϖ_sa).star_eq]
  exact ⟨hyperbolicScaleEquiv a, hyperbolicScaleEquiv_mem_unitaryIsometrySubgroup ha_sa,
    map_hyperbolicMaximalLattice_zero hϖ n⟩
/-- **Isotropic Hyperbolic Maximality** (`\label{thm:anisotropic-hyperbolic-nonuniqueness}`). -/
theorem isMaximalNormLattice_hyperbolicMaximalLattice {ϖ u₀ : R} (hϖ : Irreducible ϖ)
    (hϖ_sa : IsSelfAdjoint ϖ) (hu₀ : IsUnit (u₀ + star u₀)) (n : ℤ) :
    IsMaximalNormLattice R E (Set.range (algebraMap R E)) (hermitianHyperbolicForm E)
      (hyperbolicMaximalLattice R E n) := by
  have hπ_sa : IsSelfAdjoint (algebraMap R E ϖ) := IsSelfAdjoint.algebraMap E hϖ_sa
  have hmax0 : IsMaximalNormLattice R E (Set.range (algebraMap R E)) (hermitianHyperbolicForm E)
      (hyperbolicMaximalLattice R E 0) := by
    refine ⟨isFullLattice_hyperbolicMaximalLattice 0, isNormBounded_hyperbolicMaximalLattice 0, ?_⟩
    rintro M _ hle hMnorm
    refine le_antisymm (fun ⟨x, y⟩ hxyM ↦ ?_) hle
    rw [mem_hyperbolicMaximalLattice_iff, neg_zero]
    have coord_nonneg : ∀ {w : E}, (∀ r : R, star w * algebraMap R E r +
        star (algebraMap R E r) * w ∈ Set.range (algebraMap R E)) →
          (0 : WithTop ℤ) ≤ dvrAddVal R E w := fun {w} hw ↦ by
      by_contra hneg
      have hw_ne : w ≠ 0 := fun hw0 ↦ hneg (by simp [hw0])
      rw [dvrAddVal_of_ne_zero hw_ne, ← WithTop.coe_zero, WithTop.coe_le_coe, not_le] at hneg
      have hπinv : dvrAddVal R E (algebraMap R E ϖ)⁻¹ = ((-1 : ℤ) : WithTop ℤ) := by
        simpa using dvrAddVal_zpow_of_irreducible (E := E) hϖ (-1)
      have hz_nn : (0 : WithTop ℤ) ≤
          dvrAddVal R E (star (w⁻¹ * (algebraMap R E ϖ)⁻¹ * algebraMap R E u₀)) := by
        rw [dvrAddVal_star, dvrAddVal_mul, dvrAddVal_mul]
        have hwinv : dvrAddVal R E w⁻¹ = ((-dvrOrd R E w : ℤ) : WithTop ℤ) := by
          simpa using dvrAddVal_zpow (R := R) hw_ne (-1)
        have hpos : (0 : WithTop ℤ) ≤ dvrAddVal R E w⁻¹ + dvrAddVal R E (algebraMap R E ϖ)⁻¹ := by
          rw [hwinv, hπinv, ← WithTop.coe_zero, ← WithTop.coe_add, WithTop.coe_le_coe]
          omega
        simpa [add_assoc] using add_le_add hpos
          ((nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R)).mpr ⟨u₀, rfl⟩)
      obtain ⟨b, hb⟩ := (nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R)).mp hz_nn
      have hprod : star (algebraMap R E b) * w = (algebraMap R E ϖ)⁻¹ * algebraMap R E u₀ := by
        calc
          star (algebraMap R E b) * w =
              (w⁻¹ * (algebraMap R E ϖ)⁻¹ * algebraMap R E u₀) * w := by rw [hb, star_star]
          _ = (w⁻¹ * w) * ((algebraMap R E ϖ)⁻¹ * algebraMap R E u₀) := by ring
          _ = (algebraMap R E ϖ)⁻¹ * algebraMap R E u₀ := by rw [inv_mul_cancel₀ hw_ne, one_mul]
      have hπinv_sa : star (algebraMap R E ϖ)⁻¹ = (algebraMap R E ϖ)⁻¹ := by
        rw [← starRingEnd_apply, map_inv₀, starRingEnd_apply, hπ_sa.star_eq]
      have htr : star w * algebraMap R E b + star (algebraMap R E b) * w =
          (algebraMap R E ϖ)⁻¹ * algebraMap R E (u₀ + star u₀) := by
        have hfirst : star w * algebraMap R E b = star (star (algebraMap R E b) * w) := by
          rw [star_mul, star_star, mul_comm]
        rw [hfirst, hprod, star_mul, hπinv_sa, ← algebraMap_star_comm, map_add]
        ring
      have hmem_tr := hw b
      rw [htr, ← nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R) (E := E), dvrAddVal_mul,
        dvrAddVal_algebraMap_of_isUnit hu₀, add_zero, hπinv, ← WithTop.coe_zero,
        WithTop.coe_le_coe] at hmem_tr
      omega
    refine ⟨coord_nonneg fun b ↦ ?_, coord_nonneg fun a ↦ ?_⟩
    · have hb_mem : ((0 : E), algebraMap R E b) ∈ M := hle (mem_hyperbolicMaximalLattice_iff.mpr
        ⟨by simp, by simpa using (nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R)).mpr ⟨b, rfl⟩⟩)
      obtain ⟨r₁, hr₁⟩ := hMnorm _ (by simpa using M.add_mem hxyM hb_mem :
        (x, y + algebraMap R E b) ∈ M)
      obtain ⟨r₂, hr₂⟩ := hMnorm _ hxyM
      refine ⟨r₁ - r₂, ?_⟩
      rw [map_sub, hr₁, hr₂]
      simp only [hermitianHyperbolicForm_apply, star_add]
      ring
    · have ha_mem : (algebraMap R E a, (0 : E)) ∈ M := hle (mem_hyperbolicMaximalLattice_iff.mpr
        ⟨by simpa using (nonneg_dvrAddVal_iff_mem_range_algebraMap (R := R)).mpr ⟨a, rfl⟩, by simp⟩)
      obtain ⟨r₁, hr₁⟩ := hMnorm _ (by simpa using M.add_mem hxyM ha_mem :
        (x + algebraMap R E a, y) ∈ M)
      obtain ⟨r₂, hr₂⟩ := hMnorm _ hxyM
      refine ⟨r₁ - r₂, ?_⟩
      rw [map_sub, hr₁, hr₂]
      simp only [hermitianHyperbolicForm_apply, star_add]
      ring
  obtain ⟨g, hg, hmap⟩ := exists_unitaryIsometry_map_hyperbolicMaximalLattice (E := E) hϖ hϖ_sa n
  exact hmap ▸ (isMaximalNormLattice_map_unitaryIsometry_iff (R := R) hg).mpr hmax0
end HyperbolicLatticeStar
end HyperbolicLatticeBase
@[instance_reducible] private noncomputable def powerSeriesComplexStarRing : StarRing ℂ⟦X⟧ where
  star := PowerSeries.map (starRingEnd ℂ)
  star_involutive f := PowerSeries.ext fun _ ↦ by simp
  star_mul f g := by rw [map_mul, mul_comm]
  star_add f g := map_add _ f g
@[instance_reducible] private noncomputable def laurentSeriesComplexStarRing : StarRing ℂ⸨X⸩ where
  star f := HahnSeries.map f ((starRingEnd ℂ).toNonUnitalRingHom : ℂ →+ ℂ)
  star_involutive f := HahnSeries.ext (funext fun _ ↦ by simp)
  star_mul f g :=
    (HahnSeries.map_mul (starRingEnd ℂ).toNonUnitalRingHom (x := f) (y := g)).trans (mul_comm _ _)
  star_add f g := HahnSeries.ext (funext fun _ ↦ by simp)
private theorem laurentSeriesComplexStarModule :
    @StarModule ℂ⟦X⟧ ℂ⸨X⸩ powerSeriesComplexStarRing.toStar
      laurentSeriesComplexStarRing.toStarAddMonoid.toStar _ := by
  let _ : StarRing ℂ⟦X⟧ := powerSeriesComplexStarRing
  let _ : StarRing ℂ⸨X⸩ := laurentSeriesComplexStarRing
  refine { star_smul := fun r f ↦ ?_ }
  rw [Algebra.smul_def, Algebra.smul_def, star_mul, mul_comm]
  congr 1
  ext n
  let f_conj : ℂ →+ ℂ := (starRingEnd ℂ).toNonUnitalRingHom
  have hnot : ∀ s : Set ℕ, n < 0 → n ∉ Nat.castOrderEmbedding '' s := fun _ hlt ⟨k, _, hk⟩ ↦ by
    change (k : ℤ) = n at hk
    omega
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    change ((HahnSeries.ofPowerSeries ℤ ℂ r).map f_conj).coeff (n : ℤ) =
      (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.map (starRingEnd ℂ) r)).coeff (n : ℤ)
    rw [HahnSeries.map_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
    rfl
  · change ((HahnSeries.ofPowerSeries ℤ ℂ r).map f_conj).coeff n =
      (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.map (starRingEnd ℂ) r)).coeff n
    rw [HahnSeries.map_coeff, HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_notin_image_support (hnot _ (not_le.mp hn)),
      HahnSeries.embDomain_notin_image_support (hnot _ (not_le.mp hn)), map_zero]
/-- **Concrete Nontrivial Involutive DVR Witnesses on `(ℂ⟦X⟧, ℂ⸨X⸩)`**
(`\label{thm:anisotropic-hyperbolic-nonuniqueness}`). -/
theorem exists_laurent_complex_anisotropic_and_hyperbolic_witnesses :
    ∃ (instR : StarRing ℂ⟦X⟧) (instE : StarRing ℂ⸨X⸩),
      @StarModule ℂ⟦X⟧ ℂ⸨X⸩ instR.toStar instE.toStarAddMonoid.toStar _ ∧
      (∃ z : ℂ⟦X⟧, @star ℂ⟦X⟧ instR.toStar z ≠ z) ∧
      (∀ L : Submodule ℂ⟦X⟧ ℂ⸨X⸩,
        @IsMaximalNormLattice ℂ⟦X⟧ ℂ⸨X⸩ ℂ⸨X⸩ _ _ instE _ _ _
          (Set.range (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)) (@rankOneHermitianForm ℂ⸨X⸩ _ instE 1) L ↔
          L = dvrFracIdeal ℂ⟦X⟧ ℂ⸨X⸩ 0) ∧
      (∀ L : Submodule ℂ⟦X⟧ (ℂ⸨X⸩ × ℂ⸨X⸩),
        @IsMaximalNormLattice ℂ⟦X⟧ ℂ⸨X⸩ (ℂ⸨X⸩ × ℂ⸨X⸩) _ _ instE _ _ _
          (dvrValBall ℂ⟦X⟧ ℂ⸨X⸩ 0) (@binaryDiagForm ℂ⸨X⸩ _ instE 1 1) L ↔
          L = (dvrFracIdeal ℂ⟦X⟧ ℂ⸨X⸩ 0).prod (dvrFracIdeal ℂ⟦X⟧ ℂ⸨X⸩ 0)) ∧
      (∀ n : ℤ,
        @IsMaximalNormLattice ℂ⟦X⟧ ℂ⸨X⸩ (ℂ⸨X⸩ × ℂ⸨X⸩) _ _ instE _ _ _
          (Set.range (algebraMap ℂ⟦X⟧ ℂ⸨X⸩)) (@hermitianHyperbolicForm ℂ⸨X⸩ _ instE)
          (hyperbolicMaximalLattice ℂ⟦X⟧ ℂ⸨X⸩ n)) ∧
      Function.Injective (hyperbolicMaximalLattice ℂ⟦X⟧ ℂ⸨X⸩) := by
  let _ : StarRing ℂ⟦X⟧ := powerSeriesComplexStarRing
  let _ : StarRing ℂ⸨X⸩ := laurentSeriesComplexStarRing
  have _ : StarModule ℂ⟦X⟧ ℂ⸨X⸩ := laurentSeriesComplexStarModule
  have hX_irr : Irreducible (PowerSeries.X : ℂ⟦X⟧) := PowerSeries.irreducible_X
  have hX_sa : IsSelfAdjoint (PowerSeries.X : ℂ⟦X⟧) :=
    isSelfAdjoint_iff.mpr (PowerSeries.map_X (starRingEnd ℂ))
  have h2_unit : IsUnit ((1 : ℂ⟦X⟧) + star (1 : ℂ⟦X⟧)) := by
    rw [star_one, PowerSeries.isUnit_iff_constantCoeff, map_add, map_one]
    exact Ne.isUnit (by norm_num : ((1 : ℂ) + 1) ≠ 0)
  refine ⟨powerSeriesComplexStarRing, laurentSeriesComplexStarRing, laurentSeriesComplexStarModule,
    ⟨PowerSeries.C Complex.I, fun hI ↦ ?_⟩, fun L ↦ ?_, fun L ↦ ?_,
    isMaximalNormLattice_hyperbolicMaximalLattice hX_irr hX_sa h2_unit,
    hyperbolicMaximalLattice_injective⟩
  · have hcoeff : (starRingEnd ℂ) Complex.I = Complex.I := congrArg PowerSeries.constantCoeff hI
    have him := congrArg Complex.im hcoeff
    simp only [Complex.conj_im, Complex.I_im] at him
    norm_num at him
  · rw [unique_maximalNormLattice_rankOne_integral (R := ℂ⟦X⟧) one_ne_zero]
    simp
  · have hres : ∀ u : ℂ⟦X⟧, IsUnit u →
        dvrAddVal ℂ⟦X⟧ ℂ⸨X⸩ (algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (star u * u) * 1 + 1) = 0 := fun u _ ↦ by
      have hunit_sum : IsUnit (star u * u + 1) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, map_one]
        change IsUnit ((starRingEnd ℂ) (PowerSeries.constantCoeff u) *
          PowerSeries.constantCoeff u + 1)
        refine Ne.isUnit fun hzero ↦ ?_
        have hre := congrArg Complex.re hzero
        simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
          sub_neg_eq_add, Complex.one_re, Complex.zero_re] at hre
        nlinarith [sq_nonneg (PowerSeries.constantCoeff u).re,
          sq_nonneg (PowerSeries.constantCoeff u).im]
      have hmap : algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (star u * u) * 1 + 1 =
          algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (star u * u + 1) := by rw [mul_one, map_add, map_one]
      exact hmap ▸ dvrAddVal_algebraMap_of_isUnit hunit_sum
    rw [unique_maximalNormLattice_binary_of_unit_norm_sum (IsSelfAdjoint.one ℂ⸨X⸩)
      (IsSelfAdjoint.one ℂ⸨X⸩) one_ne_zero one_ne_zero dvrOrd_one dvrOrd_one hres 0]
    norm_num

end HermitianLattices.AnisotropicLattices
