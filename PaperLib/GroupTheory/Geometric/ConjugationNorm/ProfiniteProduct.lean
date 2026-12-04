module

public import PaperLib.GroupTheory.Geometric.ConjugationNorm.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity

/-!
# Profinite Subgroup Factorizations and No Small Subgroups

This module establishes the finite-product profiniteness theorem that a Hausdorff topological
group factoring as a finite set-theoretic product of profinite subgroups is itself profinite,
together with its norm-completion corollary and the two auxiliary ingredients: the
no-small-subgroups property of unit groups of real normed algebras and compact van Dantzig's theorem
for continuous homomorphisms into unit groups of real normed algebras, all proved under standard
Lean axioms.

## Main results

* `PaperLib.NormedAlgebra.subgroup_eq_bot_of_sub_one_norm_le_half`: in a unital real normed algebra
  `A`, any subgroup of `Aˣ` contained in the closed `1 / 2`-ball around `1` is trivial.
* `PaperLib.MonoidHom.isOpen_ker_of_continuous_units`: every homomorphism from a profinite group
  into `Aˣ` with continuous coercion to a real normed algebra `A` has open finite-index kernel and
  finite range.
* `PaperLib.TopologicalGroup.profinite_of_eq_list_prod_profinite`,
  `PaperLib.TopologicalGroup.profinite_of_eq_fin_prod_profinite`: a Hausdorff topological group
  factoring as a finite ordered product of profinite subgroups is profinite.
* `PaperLib.GroupNorm.ConjInvariant.profinite_completion_of_eq_list_prod`,
  `PaperLib.GroupNorm.ConjInvariant.profinite_completion_of_eq_fin_prod`: if a group `G` factors as
  a finite ordered product of subgroups whose restricted norm completions are profinite, then
  `ν.Completion` is profinite.

## References

* Dmitri Burago, Sergei Ivanov, and Leonid Polterovich, *Conjugation-invariant norms on groups of
  geometric origin*, Adv. Stud. Pure Math. **52** (2008), 221–250, `doi:10.2969/aspm/05210221`.
* Luis Ribes and Pavel Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010,
  `doi:10.1007/978-3-642-01642-4`.
* John S. Wilson, *Profinite Groups*, Oxford University Press, 1998,
  `doi:10.1093/oso/9780198500827.001.0001`.
-/

public section

namespace PaperLib

/-! ### 1. No Small Subgroups in Normed-Algebra Unit Groups -/

section NormedAlgebra

private theorem NormedAlgebra.three_halves_mul_norm_sub_one_le_sq {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] {S : A} (hS : ‖S - 1‖ ≤ 1 / 2) :
    (3 / 2 : ℝ) * ‖S - 1‖ ≤ ‖S ^ 2 - 1‖ := by
  let D : A := S - 1
  have hsq : S ^ 2 - 1 = (2 : ℝ) • D + D ^ 2 := by
    have hS_eq : S = 1 + D := by simp [D]
    rw [hS_eq, sq]
    have h2 : (2 : ℝ) • D = D + D := by
      calc
        (2 : ℝ) • D = (1 + 1 : ℝ) • D := by norm_num
        _ = (1 : ℝ) • D + (1 : ℝ) • D := add_smul 1 1 D
        _ = D + D := by rw [one_smul]
    rw [h2]
    noncomm_ring
  have hD2 : ‖D ^ 2‖ ≤ (1 / 2 : ℝ) * ‖D‖ := by
    calc
      ‖D ^ 2‖ = ‖D * D‖ := by rw [sq]
      _ ≤ ‖D‖ * ‖D‖ := norm_mul_le D D
      _ ≤ (1 / 2 : ℝ) * ‖D‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg D)
  have h2D : ‖(2 : ℝ) • D‖ = 2 * ‖D‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hrev : ‖(2 : ℝ) • D‖ - ‖D ^ 2‖ ≤ ‖(2 : ℝ) • D + D ^ 2‖ := by
    have htri := norm_sub_le ((2 : ℝ) • D + D ^ 2) (D ^ 2)
    rw [add_sub_cancel_right] at htri
    linarith
  rw [hsq]
  change (3 / 2 : ℝ) * ‖D‖ ≤ ‖(2 : ℝ) • D + D ^ 2‖
  linarith

/-- **No small subgroups in unit groups of real normed algebras.** Any subgroup `H ≤ Aˣ` whose
elements lie in the closed `1 / 2`-ball around `1` in `A` is trivial. -/
theorem NormedAlgebra.subgroup_eq_bot_of_sub_one_norm_le_half {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] {H : Subgroup Aˣ} (hH : ∀ u ∈ H, ‖(u : A) - 1‖ ≤ 1 / 2) :
    H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro T hT
  have hpow : ∀ j : ℕ, (3 / 2 : ℝ) ^ j * ‖(T : A) - 1‖ ≤ 1 / 2 := by
    intro j
    have hstep : ∀ k : ℕ,
        (3 / 2 : ℝ) ^ k * ‖(T : A) - 1‖ ≤ ‖((T ^ (2 ^ k) : Aˣ) : A) - 1‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hmem : T ^ (2 ^ k) ∈ H := H.pow_mem hT (2 ^ k)
        have hle : ‖((T ^ (2 ^ k) : Aˣ) : A) - 1‖ ≤ 1 / 2 := hH _ hmem
        have hsq := NormedAlgebra.three_halves_mul_norm_sub_one_le_sq hle
        have hpow_eq : ((T ^ (2 ^ (k + 1)) : Aˣ) : A) = (((T ^ (2 ^ k) : Aˣ) : A)) ^ 2 := by
          rw [pow_succ, pow_mul, Units.val_pow_eq_pow_val]
        rw [hpow_eq, pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans hsq
    exact (hstep j).trans (hH _ (H.pow_mem hT (2 ^ j)))
  have hzero : ‖(T : A) - 1‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖(T : A) - 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨j, hj⟩ :=
      pow_unbounded_of_one_lt ((1 / 2 : ℝ) / ‖(T : A) - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
    have hmul : (1 / 2 : ℝ) < (3 / 2 : ℝ) ^ j * ‖(T : A) - 1‖ := (div_lt_iff₀ hpos).mp hj
    linarith [hpow j]
  exact Units.ext (sub_eq_zero.mp (norm_eq_zero.mp hzero))

end NormedAlgebra

/-! ### 2. Profinite Linear Images -/

section VanDantzig

/-- Any group homomorphism `ψ : K →* Aˣ` from a profinite group whose coercion `K → A` is
continuous into a real normed algebra `A` has open finite-index kernel and finite range. -/
theorem MonoidHom.isOpen_ker_of_continuous_units {K A : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]
    [NormedRing A] [NormedAlgebra ℝ A]
    (ψ : K →* Aˣ) (hψ : Continuous fun k ↦ (ψ k : A)) :
    IsOpen (ψ.ker : Set K) ∧ ψ.ker.FiniteIndex ∧ Finite ψ.range := by
  have _ : T2Space K := IsTopologicalGroup.t2Space_iff_one_closed.mpr <| by
    rw [← connectedComponent_eq_singleton (1 : K)]; exact isClosed_connectedComponent
  let U : Set K := {k : K | ‖(ψ k : A) - 1‖ < 1 / 2}
  have hU_open : IsOpen U :=
    isOpen_lt ((hψ.sub continuous_const).norm) continuous_const
  have h1U : (1 : K) ∈ U := by
    change ‖(ψ 1 : A) - 1‖ < 1 / 2
    simp
  obtain ⟨N, hNU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU_open h1U
  have hmap_bot : N.toSubgroup.map ψ = ⊥ := by
    refine NormedAlgebra.subgroup_eq_bot_of_sub_one_norm_le_half ?_
    rintro u ⟨k, hk, rfl⟩
    exact (hNU hk).le
  have hN_le : N.toSubgroup ≤ ψ.ker := by
    intro k hk
    have hmem : ψ k ∈ N.toSubgroup.map ψ := ⟨k, hk, rfl⟩
    rw [hmap_bot, Subgroup.mem_bot] at hmem
    exact hmem
  have hker_open : IsOpen (ψ.ker : Set K) := Subgroup.isOpen_mono hN_le N.isOpen
  have _ : Finite (K ⧸ ψ.ker) := ψ.ker.quotient_finite_of_isOpen hker_open
  have hker_fi : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hrange_fin : Finite ψ.range :=
    Finite.of_equiv (K ⧸ ψ.ker) (QuotientGroup.quotientKerEquivRange ψ).toEquiv
  exact ⟨hker_open, hker_fi, hrange_fin⟩

end VanDantzig

/-! ### 3. Profiniteness of Finite Products of Profinite Subgroups -/

section ProfiniteProduct

private theorem continuous_list_ofFn_prod {G P : Type*} [Monoid G] [TopologicalSpace G]
    [ContinuousMul G] [TopologicalSpace P] :
    ∀ {m : ℕ} (f : Fin m → P → G), (∀ i, Continuous (f i)) →
      Continuous (fun p ↦ (List.ofFn fun i ↦ f i p).prod)
  | 0, _, _ => by
    simpa using continuous_const
  | m + 1, f, hf => by
    have hrec : Continuous (fun p ↦ (List.ofFn fun i : Fin m ↦ f i.succ p).prod) :=
      continuous_list_ofFn_prod (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hcongr : (fun p ↦ (List.ofFn fun i ↦ f i p).prod) =
        fun p ↦ f 0 p * (List.ofFn fun i : Fin m ↦ f i.succ p).prod :=
      funext fun p ↦ by simp [List.ofFn_succ]
    rw [hcongr]
    exact (hf 0).mul hrec

private theorem mem_list_ofFn_prod_range_of_image_finite {G A : Type*} [Group G] [Monoid A]
    (π : G →* A) (Ks : List (Subgroup G))
    (hKs_fin : ∀ i : Fin Ks.length, Set.Finite (π '' (Ks[i] : Set G)))
    (hprod : ∀ g : G, ∃ f : (i : Fin Ks.length) → Ks[i],
      g = (List.ofFn fun i ↦ (f i : G)).prod) :
    Set.Finite (Set.range π) := by
  let S : (i : Fin Ks.length) → Set A := fun i ↦ π '' (Ks[i] : Set G)
  have _ : ∀ i, Finite (S i) := fun i ↦ (hKs_fin i).to_subtype
  have _ : Finite ((i : Fin Ks.length) → S i) := Pi.finite
  let Φ : ((i : Fin Ks.length) → S i) → A :=
    fun u ↦ (List.ofFn fun i ↦ (u i : A)).prod
  have hsub : Set.range π ⊆ Set.range Φ := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨f, hg⟩ := hprod g
    refine ⟨fun i ↦ ⟨π (f i : G), ⟨(f i : G), (f i).2, rfl⟩⟩, ?_⟩
    calc
      Φ (fun i ↦ ⟨π (f i : G), ⟨(f i : G), (f i).2, rfl⟩⟩) =
          (List.ofFn fun i ↦ π (f i : G)).prod := rfl
      _ = ((List.ofFn fun i ↦ (f i : G)).map π).prod := by rw [List.map_ofFn]; rfl
      _ = π (List.ofFn fun i ↦ (f i : G)).prod := (map_list_prod π _).symm
      _ = π g := by rw [← hg]
  exact (Set.finite_range Φ).subset hsub

/-- **Profinite product theorem (list form).** A Hausdorff topological group `G` factoring as a
finite ordered set-theoretic product of profinite subgroups `Ks` is itself profinite (compact and
totally disconnected). -/
theorem TopologicalGroup.profinite_of_eq_list_prod_profinite {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (Ks : List (Subgroup G))
    (hKs : ∀ K ∈ Ks, CompactSpace K ∧ TotallyDisconnectedSpace K)
    (hprod : ∀ g : G, ∃ f : (i : Fin Ks.length) → Ks[i],
      g = (List.ofFn fun i ↦ (f i : G)).prod) :
    CompactSpace G ∧ TotallyDisconnectedSpace G := by
  have hKs_comp : ∀ i : Fin Ks.length, CompactSpace Ks[i] :=
    fun i ↦ (hKs Ks[i] (List.getElem_mem i.isLt)).1
  have hKs_td : ∀ i : Fin Ks.length, TotallyDisconnectedSpace Ks[i] :=
    fun i ↦ (hKs Ks[i] (List.getElem_mem i.isLt)).2
  have _ : CompactSpace ((i : Fin Ks.length) → Ks[i]) := Pi.compactSpace
  let μ : ((i : Fin Ks.length) → Ks[i]) → G :=
    fun f ↦ (List.ofFn fun i ↦ (f i : G)).prod
  have hμ_cont : Continuous μ :=
    continuous_list_ofFn_prod (fun i (f : (j : Fin Ks.length) → Ks[j]) ↦ (f i : G))
      (fun i ↦ continuous_subtype_val.comp (continuous_apply i))
  have hμ_surj : Function.Surjective μ := by
    intro g
    obtain ⟨f, rfl⟩ := hprod g
    exact ⟨f, rfl⟩
  have hcompG : CompactSpace G :=
    isCompact_univ_iff.mp (hμ_surj.range_eq ▸ isCompact_range hμ_cont)
  refine ⟨hcompG, ⟨fun s _ hs a ha b hb ↦ ?_⟩⟩
  by_contra hab
  have hne : (1 : G) ≠ a⁻¹ * b := fun h ↦ hab (inv_mul_eq_one.mp h.symm)
  obtain ⟨n, π, hπ_cont, hπ_ne⟩ :=
    TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℂ) (1 : G) (a⁻¹ * b) hne
  let E := EuclideanSpace ℂ (Fin n)
  let ψ : G →* (E →L[ℂ] E)ˣ := MonoidHom.toHomUnits π.toMonoidHom
  have hKs_fin : ∀ i : Fin Ks.length,
      Set.Finite ((ψ : G → (E →L[ℂ] E)ˣ) '' (Ks[i] : Set G)) := by
    intro i
    have _ : CompactSpace Ks[i] := hKs_comp i
    have _ : TotallyDisconnectedSpace Ks[i] := hKs_td i
    let ψi : Ks[i] →* (E →L[ℂ] E)ˣ := ψ.comp Ks[i].subtype
    have hψi_cont : Continuous fun k : Ks[i] ↦ (ψi k : E →L[ℂ] E) :=
      hπ_cont.comp continuous_subtype_val
    have _ : Finite ψi.range := (MonoidHom.isOpen_ker_of_continuous_units ψi hψi_cont).2.2
    have himg : (ψ : G → (E →L[ℂ] E)ˣ) '' (Ks[i] : Set G) = (ψi.range : Set (E →L[ℂ] E)ˣ) := by
      ext u
      simp [ψi]
    rw [himg]
    exact Set.toFinite _
  have hrange_fin : Set.Finite (ψ.range : Set (E →L[ℂ] E)ˣ) := by
    rw [MonoidHom.coe_range]
    exact mem_list_ofFn_prod_range_of_image_finite ψ Ks hKs_fin hprod
  have _ : Finite ψ.range := hrange_fin.to_subtype
  have _ : Finite (G ⧸ ψ.ker) :=
    Finite.of_equiv ψ.range (QuotientGroup.quotientKerEquivRange ψ).toEquiv.symm
  have hker_fi : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hker_pre : (ψ.ker : Set G) = (π : G → E →L[ℂ] E) ⁻¹' {1} := by
    ext x
    simp [ψ, MonoidHom.mem_ker]
    rfl
  have hker_closed : IsClosed (ψ.ker : Set G) := by
    rw [hker_pre]
    exact isClosed_singleton.preimage hπ_cont
  have hker_open : IsOpen (ψ.ker : Set G) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ hker_closed
  let H : Set G := (fun z : G ↦ a⁻¹ * z) ⁻¹' (ψ.ker : Set G)
  have hH_clopen : IsClopen H :=
    ⟨hker_closed.preimage (continuous_const.mul continuous_id),
      hker_open.preimage (continuous_const.mul continuous_id)⟩
  have haH : a ∈ H := by
    change a⁻¹ * a ∈ ψ.ker
    simp
  have hsH : s ⊆ H := hs.subset_isClopen hH_clopen ⟨a, ha, haH⟩
  have hbH : a⁻¹ * b ∈ ψ.ker := hsH hb
  have h1 : π (a⁻¹ * b) = 1 := by
    have hψ1 : ψ (a⁻¹ * b) = 1 := hbH
    exact congrArg Units.val hψ1
  exact hπ_ne (by simpa using h1.symm)

/-- **Profinite product theorem (`Fin` form).** A Hausdorff topological group `G` factoring as a
`Fin m`-indexed ordered product of profinite subgroups is itself profinite (compact and totally
disconnected). -/
theorem TopologicalGroup.profinite_of_eq_fin_prod_profinite {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {m : ℕ} (Ks : Fin m → Subgroup G)
    (hKs : ∀ i, CompactSpace (Ks i) ∧ TotallyDisconnectedSpace (Ks i))
    (hprod : ∀ g : G, ∃ f : (i : Fin m) → Ks i, g = (List.ofFn fun i ↦ (f i : G)).prod) :
    CompactSpace G ∧ TotallyDisconnectedSpace G := by
  let L : List (Subgroup G) := List.ofFn Ks
  refine TopologicalGroup.profinite_of_eq_list_prod_profinite L ?_ ?_
  · intro K hK
    rw [List.mem_ofFn] at hK
    obtain ⟨i, rfl⟩ := hK
    exact hKs i
  · intro g
    obtain ⟨f, rfl⟩ := hprod g
    have hlen : L.length = m := List.length_ofFn
    let f' : (i : Fin L.length) → L[i] := fun i ↦
      ⟨(f (i.cast hlen) : G), by
        simp [L, List.getElem_ofFn]⟩
    refine ⟨f', ?_⟩
    have hlist : (List.ofFn fun i : Fin L.length ↦ (f' i : G)) =
        List.ofFn (fun i : Fin m ↦ (f i : G)) := by
      refine List.ext_get (by simp [L]) fun k hk1 hk2 ↦ ?_
      simp [f']
    rw [hlist]

end ProfiniteProduct

/-! ### 4. Bounded-Product Norm-Completion Criterion -/

namespace GroupNorm.ConjInvariant

/-- **Bounded-product norm-completion criterion (list form).** If `G` factors as a finite
ordered product of subgroups `H ∈ Hs` whose restricted norm completions `(ν.restrict H).Completion`
are profinite, then `ν.Completion` is profinite. -/
theorem profinite_completion_of_eq_list_prod {G : Type*} [Group G]
    (ν : GroupNorm.ConjInvariant G) (Hs : List (Subgroup G))
    (hprod : ∀ g : G, ∃ f : (i : Fin Hs.length) → Hs[i],
      g = (List.ofFn fun i ↦ (f i : G)).prod)
    (hHs : ∀ H ∈ Hs,
      CompactSpace (ν.restrict H).Completion ∧
        TotallyDisconnectedSpace (ν.restrict H).Completion) :
    CompactSpace ν.Completion ∧ TotallyDisconnectedSpace ν.Completion := by
  let Ks : List (Subgroup ν.Completion) :=
    Hs.map fun H ↦ (H.map ν.toCompletion).topologicalClosure
  have hKs : ∀ K ∈ Ks, CompactSpace K ∧ TotallyDisconnectedSpace K := by
    intro K hK
    rw [List.mem_map] at hK
    obtain ⟨H, hH_mem, rfl⟩ := hK
    obtain ⟨hcomp, htd⟩ := hHs H hH_mem
    let e := (ν.completionSubgroupEquiv H).toHomeomorph
    exact ⟨e.compactSpace, e.totallyDisconnectedSpace⟩
  have hKs_comp : ∀ i : Fin Ks.length, CompactSpace Ks[i] :=
    fun i ↦ (hKs Ks[i] (List.getElem_mem i.isLt)).1
  have _ : CompactSpace ((i : Fin Ks.length) → Ks[i]) := Pi.compactSpace
  let μ : ((i : Fin Ks.length) → Ks[i]) → ν.Completion :=
    fun f ↦ (List.ofFn fun i ↦ (f i : ν.Completion)).prod
  have hμ_cont : Continuous μ :=
    continuous_list_ofFn_prod (fun i (f : (j : Fin Ks.length) → Ks[j]) ↦ (f i : ν.Completion))
      (fun i ↦ continuous_subtype_val.comp (continuous_apply i))
  have hμ_closed : IsClosed (Set.range μ) :=
    (isCompact_range hμ_cont).isClosed
  have hsub : Set.range ν.toCompletion ⊆ Set.range μ := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨f, hg⟩ := hprod g
    have hlen : Ks.length = Hs.length := List.length_map _
    let f' : (i : Fin Ks.length) → Ks[i] := fun i ↦
      ⟨ν.toCompletion (f (i.cast hlen) : G), by
        have hmem : ν.toCompletion (f (i.cast hlen) : G) ∈
            (Hs[i.cast hlen].map ν.toCompletion).topologicalClosure :=
          Subgroup.le_topologicalClosure _ ⟨_, (f (i.cast hlen)).2, rfl⟩
        simpa [Ks, List.getElem_map] using hmem⟩
    refine ⟨f', ?_⟩
    have hlist : (List.ofFn fun i : Fin Ks.length ↦ (f' i : ν.Completion)) =
        (List.ofFn fun i : Fin Hs.length ↦ (f i : G)).map ν.toCompletion := by
      rw [List.map_ofFn]
      refine List.ext_get (by simp [Ks]) fun k hk1 hk2 ↦ ?_
      simp [f']
    change (List.ofFn fun i : Fin Ks.length ↦ (f' i : ν.Completion)).prod = ν.toCompletion g
    rw [hlist, ← map_list_prod ν.toCompletion, ← hg]
  have hrange_univ : Set.range μ = Set.univ := by
    rw [← Set.univ_subset_iff, ← ν.denseRange_toCompletion.closure_range]
    exact closure_minimal hsub hμ_closed
  refine TopologicalGroup.profinite_of_eq_list_prod_profinite Ks hKs fun z ↦ ?_
  have hz : z ∈ Set.range μ := hrange_univ ▸ Set.mem_univ z
  obtain ⟨f, rfl⟩ := hz
  exact ⟨f, rfl⟩

/-- **Bounded-product norm-completion criterion (`Fin` form).** If `G` factors as a `Fin m`-indexed
ordered product of subgroups `Hs i` whose restricted norm completions are profinite, then
`ν.Completion` is profinite. -/
theorem profinite_completion_of_eq_fin_prod {G : Type*} [Group G]
    (ν : GroupNorm.ConjInvariant G) {m : ℕ} (Hs : Fin m → Subgroup G)
    (hprod : ∀ g : G, ∃ f : (i : Fin m) → Hs i, g = (List.ofFn fun i ↦ (f i : G)).prod)
    (hHs : ∀ i,
      CompactSpace (ν.restrict (Hs i)).Completion ∧
        TotallyDisconnectedSpace (ν.restrict (Hs i)).Completion) :
    CompactSpace ν.Completion ∧ TotallyDisconnectedSpace ν.Completion := by
  let L : List (Subgroup G) := List.ofFn Hs
  refine ν.profinite_completion_of_eq_list_prod L ?_ ?_
  · intro g
    obtain ⟨f, rfl⟩ := hprod g
    have hlen : L.length = m := List.length_ofFn
    let f' : (i : Fin L.length) → L[i] := fun i ↦
      ⟨(f (i.cast hlen) : G), by
        simp [L, List.getElem_ofFn]⟩
    refine ⟨f', ?_⟩
    have hlist : (List.ofFn fun i : Fin L.length ↦ (f' i : G)) =
        List.ofFn (fun i : Fin m ↦ (f i : G)) := by
      refine List.ext_get (by simp [L]) fun k hk1 hk2 ↦ ?_
      simp [f']
    rw [hlist]
  · intro H hH
    rw [List.mem_ofFn] at hH
    obtain ⟨i, rfl⟩ := hH
    exact hHs i

end GroupNorm.ConjInvariant

end PaperLib
