module

public import PaperLib.GroupTheory.Nilpotent.Nilspace.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Simplicial Completion, Cube Concatenation, and Pre-Nilspace Components

Develops simplicial subcubespaces of discrete cubes `{0, 1}^ι`, the simplicial completion theorem
(`PaperLib.Nilspace.Cubespace.hasExtensionProperty_simplicialSubcubespace`), concatenation of
adjacent cubes in pre-nilspaces (`PaperLib.Nilspace.Cubespace.IsPreNilspace.concat_mem`), and the
decomposition of any pre-nilspace into ergodic nilspace components
(`PaperLib.Nilspace.Cubespace.componentSetoid`,
`PaperLib.Nilspace.Cubespace.isNilspace_induced_component`).

## Main definitions

* `PaperLib.Nilspace.Cubespace.IsBoolCubeMorph`, `PaperLib.Nilspace.Cubespace.boolCube`,
  `PaperLib.Nilspace.Cubespace.supportedCube`,
  `PaperLib.Nilspace.Cubespace.simplicialSubcubespace`, `PaperLib.Nilspace.Cubespace.downset`:
  $\{0, 1\}^\iota$ cubespace and simplicial subcubespaces.
* `PaperLib.Nilspace.Cubespace.edgeRel`, `PaperLib.Nilspace.Cubespace.componentSetoid`:
  $1$-cube connectivity relation and component setoid of a pre-nilspace.

## Main results

* `PaperLib.Nilspace.Cubespace.simplicial_extend_preNilspace`,
  `PaperLib.Nilspace.Cubespace.hasExtensionProperty_simplicialSubcubespace`: every simplicial
  subcubespace of a finite discrete cube has the extension property.
* `PaperLib.Nilspace.Cubespace.IsPreNilspace.concat_mem`: concatenation of adjacent cubes in a
  pre-nilspace.
* `PaperLib.Nilspace.Cubespace.equivalence_edgeRel`,
  `PaperLib.Nilspace.Cubespace.isNilspace_induced_component`: partition of a pre-nilspace into
  ergodic nilspace components.

## References

* B. Host and B. Kra, *Parallelepipeds, nilpotent groups and Gowers norms*, Bull. Soc. Math.
  France 136 (2008), no. 3, 405–437. DOI: `10.24033/bsmf.2561`.
* O. Antolín Camarena and B. Szegedy, *Nilspaces, nilmanifolds and their morphisms*, preprint
  (2010), `arXiv:1009.3825`.
* P. Candela, *Notes on nilspaces: algebraic aspects*, Discrete Anal. (2017), Paper No. 15, 59 pp.
  DOI: `10.19086/da.2419`.
* B. Host and B. Kra, *Nilpotent Structures in Ergodic Theory*, Mathematical Surveys and
  Monographs 236, AMS, 2018. DOI: `10.1090/surv/236`.
-/

public section

open PaperLib.DiscreteCube

namespace PaperLib.Nilspace.Cubespace

section SimplicialCompletion

/-- A map `φ : (Fin m → Bool) → (ι → Bool)` is a coordinatewise discrete-cube morphism into
`{0, 1}^ι`. -/
@[expose] def IsBoolCubeMorph {m : ℕ} {ι : Type*} (φ : (Fin m → Bool) → (ι → Bool)) : Prop :=
  ∀ j : ι, (∃ b : Bool, ∀ v, φ v j = b) ∨ ∃ (i : Fin m) (k : Bool), ∀ v, φ v j = (v i ^^ k)

theorem isBoolCubeMorph_iff_isMorph {m n : ℕ} {φ : (Fin m → Bool) → (Fin n → Bool)} :
    IsBoolCubeMorph φ ↔ IsMorph φ :=
  isMorph_iff.symm

/-- The cubespace `{0, 1}^ι` on `ι → Bool` whose cubes are coordinatewise cube morphisms. -/
@[expose] def boolCube (ι : Type*) : Cubespace (ι → Bool) where
  cubes m := {φ | IsBoolCubeMorph φ}
  comp' {m₁ m₂ φ} ψ hφ j := by
    rcases hφ j with ⟨b, hb⟩ | ⟨i, k, hik⟩
    · exact Or.inl ⟨b, fun v ↦ hb (ψ v)⟩
    · rcases ψ.coord_char i with ⟨b, hb⟩ | ⟨r, k', hrk⟩
      · exact Or.inl ⟨b ^^ k, fun v ↦ by simp [hik (ψ v), hb v]⟩
      · refine Or.inr ⟨r, k' ^^ k, fun v ↦ ?_⟩
        simp only [Function.comp_apply, hik (ψ v), hrk v]
        cases v r <;> cases k' <;> cases k <;> rfl
  cubes_zero' φ j := Or.inl ⟨φ (zero 0) j, fun v ↦ by
    have hv : v = zero 0 := funext fun i ↦ Fin.elim0 i
    subst hv
    rfl⟩

@[simp, grind =]
theorem mem_cubes_boolCube_iff {ι : Type*} {m : ℕ} {φ : (Fin m → Bool) → (ι → Bool)} :
    φ ∈ (boolCube ι).cubes m ↔ IsBoolCubeMorph φ :=
  Iff.rfl

/-- Subset `{0, 1}^ι_h` of `ι → Bool` consisting of vectors supported inside `h : Finset ι`. -/
@[expose] def supportedCube (ι : Type*) (h : Finset ι) : Set (ι → Bool) :=
  {v | ∀ j ∉ h, v j = false}

/-- The simplicial subcubespace of `boolCube ι` associated to a set system `H : Set (Finset ι)`. -/
@[expose] def simplicialSubcubespace {ι : Type*} (H : Set (Finset ι)) :
    Subcubespace (boolCube ι) where
  carrier := {v | ∃ h ∈ H, v ∈ supportedCube ι h}
  toCubespace :=
    { cubes := fun m ↦
        {q | ∃ h ∈ H, (Subtype.val ∘ q) ∈ (boolCube ι).cubes m ∧
          ∀ v, (q v).1 ∈ supportedCube ι h}
      comp' := fun φ ⟨h, hh, hq, hsupp⟩ ↦
        ⟨h, hh, (boolCube ι).cubes_comp φ hq, fun v ↦ hsupp _⟩
      cubes_zero' := fun q ↦ by
        obtain ⟨h, hh, hsupp⟩ := (q (zero 0)).2
        refine ⟨h, hh, (boolCube ι).mem_cubes_zero _, fun v ↦ ?_⟩
        have hv : v = zero 0 := funext fun i ↦ Fin.elim0 i
        subst hv
        exact hsupp }
  mem_cubes_coe' := fun ⟨_, _, hq, _⟩ ↦ hq

/-- Downward closure of a set system `H` on `Finset ι`. -/
@[expose] def downset {ι : Type*} (H : Set (Finset ι)) : Set (Finset ι) :=
  {h' | ∃ h ∈ H, h' ⊆ h}

theorem simplicial_extend_preNilspace {ι : Type*} [Finite ι]
    (H : Set (Finset ι)) {X : Type*} [Nonempty X] (C_X : Cubespace X) [IsPreNilspace C_X]
    (g' : Hom (simplicialSubcubespace H).toCubespace C_X) :
    ∃ g : Hom (boolCube ι) C_X, ∀ p : (simplicialSubcubespace H).carrier, g p.1 = g' p := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hH : H = ∅
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨Hom.const _ _ x₀, fun p ↦ ?_⟩
    exfalso
    rcases p.2 with ⟨h, hh, _⟩
    rw [hH] at hh
    exact hh
  · obtain ⟨h₀, hh₀⟩ := Set.nonempty_iff_ne_empty.mpr hH
    let D₀ : Finset (Finset ι) := Finset.univ.filter fun h' ↦ h' ∈ downset H
    have hD₀_down : ∀ {a b : Finset ι}, a ∈ D₀ → b ⊆ a → b ∈ D₀ := by
      intro a b ha hba
      obtain ⟨h, hh, hah⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, hba.trans hah⟩
    have hempty_D₀ : (∅ : Finset ι) ∈ D₀ :=
      hD₀_down (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, hh₀, Finset.Subset.rfl⟩)
        (Finset.empty_subset _)
    have hsub : ∀ {D : Finset (Finset ι)},
        (∀ {a b : Finset ι}, a ∈ D → b ⊆ a → b ∈ D) → (∅ : Finset ι) ∈ D →
        ∀ gD : Hom (simplicialSubcubespace (D : Set (Finset ι))).toCubespace C_X,
        ∃ gFull : Hom (boolCube ι) C_X,
          ∀ p : (simplicialSubcubespace (D : Set (Finset ι))).carrier, gFull p.1 = gD p := by
      intro D
      have hcard_ind : ∀ k : ℕ, ∀ D : Finset (Finset ι),
          (Finset.univ \ D).card = k →
          (∀ {a b : Finset ι}, a ∈ D → b ⊆ a → b ∈ D) → (∅ : Finset ι) ∈ D →
          ∀ gD : Hom (simplicialSubcubespace (D : Set (Finset ι))).toCubespace C_X,
          ∃ gFull : Hom (boolCube ι) C_X,
            ∀ p : (simplicialSubcubespace (D : Set (Finset ι))).carrier, gFull p.1 = gD p := by
        intro k
        induction k with
        | zero =>
          intro D hk _ _ gD
          have hDuniv : D = Finset.univ := by
            rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
            exact Finset.eq_univ_iff_forall.mpr fun s ↦ hk (Finset.mem_univ s)
          have hin : ∀ v : ι → Bool, v ∈ (simplicialSubcubespace (D : Set (Finset ι))).carrier :=
            fun v ↦ ⟨Finset.univ, by simp [hDuniv], fun j hj ↦ by simp at hj⟩
          let gFull : Hom (boolCube ι) C_X :=
            { toFun := fun v ↦ gD ⟨v, hin v⟩
              map_cube' := fun {m} {q} hq ↦ by
                have hqD : (fun v ↦ (⟨q v, hin (q v)⟩ :
                    (simplicialSubcubespace (D : Set (Finset ι))).carrier)) ∈
                    (simplicialSubcubespace (D : Set (Finset ι))).toCubespace.cubes m :=
                  ⟨Finset.univ, by simp [hDuniv], hq, fun v j hj ↦ by simp at hj⟩
                exact gD.map_cube hqD }
          exact ⟨gFull, fun _ ↦ rfl⟩
        | succ k ih =>
          intro D hk hdown hempty gD
          have hne_sdiff : (Finset.univ \ D).Nonempty := by
            rw [← Finset.card_pos, hk]
            omega
          obtain ⟨h', hh'_mem, hh'_min⟩ :=
            Finset.exists_min_image (Finset.univ \ D) Finset.card hne_sdiff
          have hh'_notin : h' ∉ D := (Finset.mem_sdiff.mp hh'_mem).2
          have hh'_ne_empty : h' ≠ ∅ := fun h ↦ hh'_notin (h ▸ hempty)
          have hproper : ∀ s ⊂ h', s ∈ D := by
            intro s hs
            by_contra hsnot
            have hs_mem : s ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsnot⟩
            have hle := hh'_min s hs_mem
            have hlt := Finset.card_lt_card hs
            omega
          let D' : Finset (Finset ι) := insert h' D
          have hcard' : (Finset.univ \ D').card = k := by
            have hsub_eq : Finset.univ \ D' = (Finset.univ \ D).erase h' := by
              ext x; simp [D', Finset.mem_sdiff, Finset.mem_erase]
            rw [hsub_eq, Finset.card_erase_of_mem hh'_mem, hk]
            omega
          have hdown' : ∀ {a b : Finset ι}, a ∈ D' → b ⊆ a → b ∈ D' := by
            intro a b ha hba
            rcases Finset.mem_insert.mp ha with rfl | haD
            · by_cases heq : b = a
              · subst heq; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem
                  (hproper b (Finset.ssubset_iff_subset_ne.mpr ⟨hba, heq⟩))
            · exact Finset.mem_insert_of_mem (hdown haD hba)
          have hempty' : (∅ : Finset ι) ∈ D' := Finset.mem_insert_of_mem hempty
          let m := h'.card
          have hm_pos : 0 < m := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hh'_ne_empty)
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
          have hcard_e : Fintype.card h' = m' + 1 := by
            rw [Fintype.card_coe]
            change m = m' + 1
            rw [hm']
          let e : Fin (m' + 1) ≃ h' := (Fintype.equivFinOfCardEq hcard_e).symm
          let embed : (Fin (m' + 1) → Bool) → (ι → Bool) :=
            fun v j ↦ if hj : j ∈ h' then v (e.symm ⟨j, hj⟩) else false
          have hembed_inj : Function.Injective embed := by
            intro u v huv
            ext i
            have hi := congr_fun huv (e i).1
            simp only [embed, (e i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply] at hi
            exact hi
          have hembed_morph : embed ∈ (boolCube ι).cubes (m' + 1) := by
            intro j
            by_cases hj : j ∈ h'
            · exact Or.inr ⟨e.symm ⟨j, hj⟩, false, fun v ↦ by simp [embed, hj]⟩
            · exact Or.inl ⟨false, fun v ↦ by simp [embed, hj]⟩
          have h_of_ne_one : ∀ {v : Fin (m' + 1) → Bool}, v ≠ one (m' + 1) →
              embed v ∈ (simplicialSubcubespace (D : Set (Finset ι))).carrier := by
            intro v hv
            obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m' + 1), v i₀ = false := by
              by_contra hall
              push Not at hall
              apply hv
              ext i
              exact Bool.eq_true_of_not_eq_false (hall i)
            let s := h'.erase (e i₀).1
            have hs_sub : s ⊂ h' := Finset.erase_ssubset (e i₀).2
            refine ⟨s, hproper s hs_sub, fun j hj ↦ ?_⟩
            by_cases hj' : j ∈ h'
            · have hjeq : j = (e i₀).1 := by
                by_contra hne
                exact hj (Finset.mem_erase.mpr ⟨hne, hj'⟩)
              have hes : e.symm ⟨j, hj'⟩ = i₀ := by
                apply e.injective
                ext
                simp [hjeq]
              simp [embed, hj', hes, hi₀]
            · simp [embed, hj']
          let q' : {v : Fin (m' + 1) → Bool // v ≠ one (m' + 1)} → X :=
            fun p ↦ gD ⟨embed p.1, h_of_ne_one p.2⟩
          have hq'_corner : IsCorner C_X q' := by
            intro i
            let s := h'.erase (e i).1
            have hs_mem : s ∈ D := hproper s (Finset.erase_ssubset (e i).2)
            let faceCube : (Fin m' → Bool) →
                (simplicialSubcubespace (D : Set (Finset ι))).carrier :=
              fun w ↦ ⟨embed (Fin.insertNth i false w),
                h_of_ne_one (fun h ↦ by have hi := congr_fun h i; simp at hi)⟩
            have hfc_mem : faceCube ∈
                (simplicialSubcubespace (D : Set (Finset ι))).toCubespace.cubes m' := by
              refine ⟨s, hs_mem, ?_, fun w j hj ↦ ?_⟩
              · let φw : DiscreteCube.Hom m' (m' + 1) :=
                  ⟨fun w : Fin m' → Bool ↦ Fin.insertNth i false w,
                    isMorph_iff.mpr fun r ↦ by
                      rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨j, rfl⟩
                      · exact Or.inl ⟨false, fun _ ↦ by simp⟩
                      · exact Or.inr ⟨j, false, fun _ ↦ by simp⟩⟩
                exact (boolCube ι).cubes_comp φw hembed_morph
              · by_cases hj' : j ∈ h'
                · have hjeq : j = (e i).1 := by
                    by_contra hne
                    exact hj (Finset.mem_erase.mpr ⟨hne, hj'⟩)
                  have hes : e.symm ⟨j, hj'⟩ = i := by
                    apply e.injective
                    ext
                    simp [hjeq]
                  simp [faceCube, embed, hj', hes]
                · simp [faceCube, embed, hj']
            exact gD.map_cube hfc_mem
          obtain ⟨qcomp, hqcomp_mem, hqcomp_eq⟩ := IsPreNilspace.complete q' hq'_corner
          let topPt : ι → Bool := embed (one (m' + 1))
          have h_of_ne_top_D' : ∀ {v : ι → Bool},
              v ∈ (simplicialSubcubespace (D' : Set (Finset ι))).carrier → v ≠ topPt →
              v ∈ (simplicialSubcubespace (D : Set (Finset ι))).carrier := by
            intro v ⟨a, haD', ha_supp⟩ hvne
            rcases Finset.mem_insert.mp haD' with rfl | haD
            · have hv_mem : ∃ j ∈ a, v j = false := by
                by_contra hall
                push Not at hall
                apply hvne
                ext j
                by_cases hj : j ∈ a
                · simp [topPt, embed, hj, Bool.eq_true_of_not_eq_false (hall j hj)]
                · simp [topPt, embed, hj, ha_supp j hj]
              obtain ⟨j, hj_a, hvj⟩ := hv_mem
              refine ⟨a.erase j, hproper (a.erase j) (Finset.erase_ssubset hj_a), fun r hr ↦ ?_⟩
              by_cases hrj : r = j
              · subst hrj; exact hvj
              · exact ha_supp r fun hra ↦ hr (Finset.mem_erase.mpr ⟨hrj, hra⟩)
            · exact ⟨a, haD, ha_supp⟩
          let gD'_fun : (simplicialSubcubespace (D' : Set (Finset ι))).carrier → X :=
            fun p ↦ if hp : p.1 = topPt then qcomp (one (m' + 1))
              else gD ⟨p.1, h_of_ne_top_D' p.2 hp⟩
          have hgD'_eq_D : ∀ p : (simplicialSubcubespace (D : Set (Finset ι))).carrier,
              gD'_fun ⟨p.1, by
                rcases p.2 with ⟨a, ha, hasupp⟩
                exact ⟨a, Finset.mem_insert_of_mem ha, hasupp⟩⟩ = gD p := by
            intro p
            dsimp only [gD'_fun]
            split_ifs with hp
            · exfalso
              rcases p.2 with ⟨a, haD, hasupp⟩
              have hsub_a : h' ⊆ a := by
                intro j hj
                by_contra hja
                have h1 := hasupp j hja
                have h2 : topPt j = true := by simp [topPt, embed, hj]
                rw [hp, h2] at h1
                cases h1
              exact hh'_notin (hdown haD hsub_a)
            · rfl
          have hgD'_cube : ∀ {n : ℕ} {q : (Fin n → Bool) →
              (simplicialSubcubespace (D' : Set (Finset ι))).carrier},
              q ∈ (simplicialSubcubespace (D' : Set (Finset ι))).toCubespace.cubes n →
              (gD'_fun ∘ q) ∈ C_X.cubes n := by
            intro n q ⟨a, haD', hq_morph, hq_supp⟩
            rcases Finset.mem_insert.mp haD' with ha_eq | haD
            · let φ : (Fin n → Bool) → (Fin (m' + 1) → Bool) := fun v i ↦ (q v).1 (e i).1
              have hφ : IsMorph φ := isMorph_iff.mpr fun i ↦ hq_morph (e i).1
              have hq_eq_embed : ∀ v, (q v).1 = embed (φ v) := by
                intro v
                ext j
                by_cases hj : j ∈ h'
                · simp only [embed, hj, ↓reduceDIte, φ]
                  exact congrArg (q v).1
                    (congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)).symm
                · have hja : j ∉ a := ha_eq ▸ hj
                  simp [embed, hj, hq_supp v j hja]
              have hfun_eq : (gD'_fun ∘ q) = qcomp ∘ (⟨φ, hφ⟩ : DiscreteCube.Hom n (m' + 1)) := by
                ext v
                dsimp only [Function.comp_apply, gD'_fun, DiscreteCube.coe_mk]
                split_ifs with hv
                · have hφ1 : φ v = one (m' + 1) := hembed_inj ((hq_eq_embed v).symm.trans hv)
                  rw [hφ1]
                · have hφne : φ v ≠ one (m' + 1) :=
                    fun h ↦ hv ((hq_eq_embed v).trans (congrArg embed h))
                  have hsub1 := hqcomp_eq (φ v) hφne
                  have heq_p : (⟨(q v).1, h_of_ne_top_D' (q v).2 hv⟩ :
                      (simplicialSubcubespace (D : Set (Finset ι))).carrier) =
                      ⟨embed (φ v), h_of_ne_one hφne⟩ := Subtype.ext (hq_eq_embed v)
                  rw [heq_p]
                  exact hsub1.symm
              rw [hfun_eq]
              exact C_X.cubes_comp ⟨φ, hφ⟩ hqcomp_mem
            · have hqD : (fun v ↦ (⟨(q v).1, ⟨a, haD, hq_supp v⟩⟩ :
                  (simplicialSubcubespace (D : Set (Finset ι))).carrier)) ∈
                  (simplicialSubcubespace (D : Set (Finset ι))).toCubespace.cubes n :=
                ⟨a, haD, hq_morph, hq_supp⟩
              have hfun_eq : (gD'_fun ∘ q) = gD ∘ fun v ↦ ⟨(q v).1, ⟨a, haD, hq_supp v⟩⟩ := by
                ext v
                exact hgD'_eq_D ⟨(q v).1, ⟨a, haD, hq_supp v⟩⟩
              rw [hfun_eq]
              exact gD.map_cube hqD
          obtain ⟨gFull, hgFull⟩ := ih D' hcard' hdown' hempty' ⟨gD'_fun, hgD'_cube⟩
          refine ⟨gFull, fun p ↦ ?_⟩
          have hpD' : p.1 ∈ (simplicialSubcubespace (D' : Set (Finset ι))).carrier := by
            rcases p.2 with ⟨a, ha, has⟩
            exact ⟨a, Finset.mem_insert_of_mem ha, has⟩
          exact (hgFull ⟨p.1, hpD'⟩).trans (hgD'_eq_D p)
      exact fun hdown hempty gD ↦ hcard_ind (Finset.univ \ D).card D rfl hdown hempty gD
    let gD₀_fun : (simplicialSubcubespace (D₀ : Set (Finset ι))).carrier → X :=
      fun p ↦ g' ⟨p.1, by
        rcases p.2 with ⟨a, ha, hasupp⟩
        obtain ⟨h, hh, hah⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        exact ⟨h, hh, fun j hj ↦ hasupp j fun hj' ↦ hj (hah hj')⟩⟩
    have hgD₀_cube : ∀ {n : ℕ} {q : (Fin n → Bool) →
        (simplicialSubcubespace (D₀ : Set (Finset ι))).carrier},
        q ∈ (simplicialSubcubespace (D₀ : Set (Finset ι))).toCubespace.cubes n →
        (gD₀_fun ∘ q) ∈ C_X.cubes n := by
      intro n q ⟨a, ha, hq_morph, hq_supp⟩
      obtain ⟨h, hh, hah⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      let qH : (Fin n → Bool) → (simplicialSubcubespace H).carrier :=
        fun v ↦ ⟨(q v).1, ⟨h, hh, fun j hj ↦ hq_supp v j fun hj' ↦ hj (hah hj')⟩⟩
      have hqH : qH ∈ (simplicialSubcubespace H).toCubespace.cubes n :=
        ⟨h, hh, hq_morph, fun v j hj ↦ hq_supp v j fun hj' ↦ hj (hah hj')⟩
      exact g'.map_cube hqH
    obtain ⟨gFull, hgFull⟩ := hsub hD₀_down hempty_D₀ ⟨gD₀_fun, hgD₀_cube⟩
    refine ⟨gFull, fun p ↦ ?_⟩
    have hpD₀ : p.1 ∈ (simplicialSubcubespace (D₀ : Set (Finset ι))).carrier := by
      rcases p.2 with ⟨h, hh, hsupp⟩
      exact ⟨h, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h, hh, Finset.Subset.rfl⟩), hsupp⟩
    exact hgFull ⟨p.1, hpD₀⟩

/-- Simplicial completion: every simplicial subcubespace `P` of `{0, 1}^ι`
has the extension property in `{0, 1}^ι`. -/
theorem hasExtensionProperty_simplicialSubcubespace {ι : Type*} [Finite ι]
    (H : Set (Finset ι)) : (simplicialSubcubespace H).HasExtensionProperty :=
  fun C_X _ g' ↦ simplicial_extend_preNilspace H C_X g'

end SimplicialCompletion

section ConcatAndComponents

variable {X : Type*}

/-- Concatenation of two adjacent cubes `q₁ ≺ q₂` on `{0, 1}^{n + 1}` belongs to `C.cubes (n + 1)`
whenever `C` is a pre-nilspace. -/
theorem IsPreNilspace.concat_mem {C : Cubespace X} [IsPreNilspace C] {n : ℕ}
    {q₁ q₂ : (Fin (n + 1) → Bool) → X} (hq₁ : q₁ ∈ C.cubes (n + 1))
    (hq₂ : q₂ ∈ C.cubes (n + 1)) (hadj : Adjacent q₁ q₂) :
    concat q₁ q₂ ∈ C.cubes (n + 1) := by
  have hneX : Nonempty X := ⟨q₁ (zero (n + 1))⟩
  let h₁ : Finset (Fin (n + 2)) := Finset.univ.erase (Fin.last (n + 1))
  let h₂ : Finset (Fin (n + 2)) := Finset.univ.erase ⟨n, by omega⟩
  let H : Set (Finset (Fin (n + 2))) := {h₁, h₂}
  let P := simplicialSubcubespace H
  have hmem₁ : ∀ v : Fin (n + 2) → Bool, v (Fin.last (n + 1)) = false → v ∈ P.carrier := by
    intro v hv
    refine ⟨h₁, Set.mem_insert _ _, fun j hj ↦ ?_⟩
    have hj_eq : j = Fin.last (n + 1) := by
      by_contra hne
      exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    subst hj_eq
    exact hv
  have hmem₂ : ∀ v : Fin (n + 2) → Bool, v ⟨n, by omega⟩ = false → v ∈ P.carrier := by
    intro v hv
    refine ⟨h₂, Set.mem_insert_of_mem _ rfl, fun j hj ↦ ?_⟩
    have hj_eq : j = ⟨n, by omega⟩ := by
      by_contra hne
      exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    subst hj_eq
    exact hv
  let fFun : P.carrier → X := fun p ↦
    if p.1 (Fin.last (n + 1)) = false then
      q₁ (Fin.snoc (fun i : Fin n ↦ p.1 ⟨i.1, by omega⟩) (!p.1 ⟨n, by omega⟩))
    else
      q₂ (Fin.snoc (fun i : Fin n ↦ p.1 ⟨i.1, by omega⟩) (p.1 (Fin.last (n + 1))))
  have hf_cube : ∀ {m : ℕ} {q : (Fin m → Bool) → P.carrier}, q ∈ P.toCubespace.cubes m →
      (fFun ∘ q) ∈ C.cubes m := by
    intro m q ⟨h, hh, hq_morph, hq_supp⟩
    have hqm : ∀ j : Fin (n + 2),
        (∃ b : Bool, ∀ v, (q v).1 j = b) ∨
        ∃ (i : Fin m) (k : Bool), ∀ v, (q v).1 j = (v i ^^ k) := hq_morph
    rcases hh with rfl | rfl
    · have hfalse : ∀ v, (q v).1 (Fin.last (n + 1)) = false :=
        fun v ↦ hq_supp v (Fin.last (n + 1)) (Finset.notMem_erase _ _)
      let φ₁ : (Fin m → Bool) → (Fin (n + 1) → Bool) :=
        fun v ↦ Fin.snoc (fun i : Fin n ↦ (q v).1 ⟨i.1, by omega⟩) (!(q v).1 ⟨n, by omega⟩)
      have hφ₁ : IsMorph φ₁ := isMorph_iff.mpr fun j ↦ by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
        · simpa [φ₁] using hqm ⟨i.1, by omega⟩
        · rcases hqm ⟨n, by omega⟩ with ⟨b, hb⟩ | ⟨r, k, hrk⟩
          · exact Or.inl ⟨!b, fun v ↦ by simp [φ₁, hb v]⟩
          · exact Or.inr ⟨r, !k, fun v ↦ by
              simp only [φ₁, Fin.snoc_last, hrk v]
              cases v r <;> cases k <;> rfl⟩
      have heq : (fFun ∘ q) = q₁ ∘ (⟨φ₁, hφ₁⟩ : DiscreteCube.Hom m (n + 1)) := by
        ext v
        simp [fFun, hfalse v, φ₁]
      rw [heq]
      exact C.cubes_comp ⟨φ₁, hφ₁⟩ hq₁
    · have hfalse : ∀ v, (q v).1 ⟨n, by omega⟩ = false :=
        fun v ↦ hq_supp v ⟨n, by omega⟩ (Finset.notMem_erase _ _)
      let φ₂ : (Fin m → Bool) → (Fin (n + 1) → Bool) :=
        fun v ↦ Fin.snoc (fun i : Fin n ↦ (q v).1 ⟨i.1, by omega⟩) ((q v).1 (Fin.last (n + 1)))
      have hφ₂ : IsMorph φ₂ := isMorph_iff.mpr fun j ↦ by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
        · simpa [φ₂] using hqm ⟨i.1, by omega⟩
        · simpa [φ₂] using hqm (Fin.last (n + 1))
      have heq : (fFun ∘ q) = q₂ ∘ (⟨φ₂, hφ₂⟩ : DiscreteCube.Hom m (n + 1)) := by
        ext v
        dsimp only [Function.comp_apply, fFun, DiscreteCube.coe_mk, φ₂]
        split_ifs with hlast
        · have h1 := congr_fun (adjacent_iff.mp hadj) (fun i : Fin n ↦ (q v).1 ⟨i.1, by omega⟩)
          simp only [slice_apply, hfalse v, Bool.not_false, hlast] at h1 ⊢
          exact h1
        · rfl
      rw [heq]
      exact C.cubes_comp ⟨φ₂, hφ₂⟩ hq₂
  obtain ⟨g, hg⟩ := @simplicial_extend_preNilspace (Fin (n + 2)) _ H X hneX C _ ⟨fFun, hf_cube⟩
  let φ : DiscreteCube.Hom (n + 1) (n + 2) :=
    ⟨fun v ↦ Fin.snoc (Fin.snoc (Fin.init v) (!v (Fin.last n))) (v (Fin.last n)),
      isMorph_iff.mpr fun j ↦ by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last j' with ⟨i, rfl⟩ | rfl
          · exact Or.inr ⟨Fin.castSucc i, false, fun v ↦ by
              simp [Fin.init_def]⟩
          · exact Or.inr ⟨Fin.last n, true, fun v ↦ by
              simp [Fin.snoc_castSucc, Fin.snoc_last]⟩
        · exact Or.inr ⟨Fin.last n, false, fun v ↦ by simp⟩⟩
  have hcomp_eq : concat q₁ q₂ = (g ∘ φ) := by
    ext v
    rw [concat_def]
    dsimp only [Function.comp_apply, DiscreteCube.coe_mk, φ]
    cases hv : v (Fin.last n) with
    | false =>
      let p : P.carrier := ⟨Fin.snoc (Fin.snoc (Fin.init v) (!v (Fin.last n))) (v (Fin.last n)),
        hmem₁ _ (by simp [hv])⟩
      have hgp : g p.1 = fFun p := hg p
      rw [show (Fin.snoc (Fin.snoc (Fin.init v) !false) false) = p.1 by simp [p, hv], hgp]
      have hlast : p.1 (Fin.last (n + 1)) = false := by simp [p, hv]
      have hn : p.1 ⟨n, by omega⟩ = true := by
        have hcs : (⟨n, by omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.last n) := Fin.ext rfl
        rw [hcs]
        simp [p, hv]
      have hinit : (fun i : Fin n ↦ p.1 ⟨i.1, by omega⟩) = Fin.init v := by
        ext i
        have h1 : (⟨i.1, by omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.castSucc i) := Fin.ext rfl
        rw [h1]
        simp [p, Fin.init_def]
      simp [fFun, hlast, hn, hinit, slice_apply]
    | true =>
      let p : P.carrier := ⟨Fin.snoc (Fin.snoc (Fin.init v) (!v (Fin.last n))) (v (Fin.last n)),
        hmem₂ _ (by
          have hcs : (⟨n, by omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.last n) := Fin.ext rfl
          rw [hcs]
          simp [hv])⟩
      have hgp : g p.1 = fFun p := hg p
      rw [show (Fin.snoc (Fin.snoc (Fin.init v) !true) true) = p.1 by simp [p, hv], hgp]
      have hlast : p.1 (Fin.last (n + 1)) = true := by simp [p, hv]
      have hinit : (fun i : Fin n ↦ p.1 ⟨i.1, by omega⟩) = Fin.init v := by
        ext i
        have h1 : (⟨i.1, by omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.castSucc i) := Fin.ext rfl
        rw [h1]
        simp [p, Fin.init_def]
      simp [fFun, hlast, hinit, slice_apply]
  rw [hcomp_eq]
  exact C.cubes_comp φ (g.map_cube (fun j ↦ Or.inr ⟨j, false, fun v ↦ (Bool.xor_false (v j)).symm⟩))

/-- The `1`-cube connectivity relation on a pre-nilspace `(X, C)`: `x ~ y` iff `(x, y)` is a
`1`-cube. -/
@[expose] def edgeRel (C : Cubespace X) (x y : X) : Prop :=
  (fun v : Fin 1 → Bool ↦ if v 0 then y else x) ∈ C.cubes 1

theorem edgeRel_def (C : Cubespace X) (x y : X) :
    edgeRel C x y = ((fun v : Fin 1 → Bool ↦ if v 0 then y else x) ∈ C.cubes 1) :=
  rfl

/-- On any pre-nilspace `C`, `edgeRel C` is an equivalence relation. -/
theorem equivalence_edgeRel (C : Cubespace X) [IsPreNilspace C] : Equivalence (edgeRel C) where
  refl x := by
    rw [edgeRel_def]
    convert C.const_mem_cubes 1 x using 1
    ext v; split_ifs <;> rfl
  symm {x y} hxy := by
    rw [edgeRel_def] at hxy ⊢
    let θ := CubeEquiv.flipCoord (0 : Fin 1)
    have heq : (fun v : Fin 1 → Bool ↦ if v 0 then x else y) =
        (fun v : Fin 1 → Bool ↦ if v 0 then y else x) ∘ θ := by
      ext v
      simp only [Function.comp_apply, θ, CubeEquiv.flipCoord_apply, ↓reduceIte]
      cases v 0 <;> rfl
    rw [heq]
    exact C.cubes_comp θ.toHom hxy
  trans {x y z} hxy hyz := by
    rw [edgeRel_def] at hxy hyz ⊢
    let q₁ : (Fin 1 → Bool) → X := fun v ↦ if v 0 then y else x
    let q₂ : (Fin 1 → Bool) → X := fun v ↦ if v 0 then z else y
    have hadj : Adjacent q₁ q₂ := by
      rw [adjacent_iff]
      ext v
      simp [q₁, q₂, slice_apply, Fin.snoc]
    have hc := IsPreNilspace.concat_mem hxy hyz hadj
    convert hc using 1
    ext v
    rw [concat_def]
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    cases hv : v 0 <;> simp [h0, hv, slice_apply, Fin.snoc]

/-- Setoid of ergodic components on a pre-nilspace `(X, C)`. -/
@[expose] def componentSetoid (C : Cubespace X) [IsPreNilspace C] : Setoid X :=
  ⟨edgeRel C, equivalence_edgeRel C⟩

/-- Each equivalence class `S` of `edgeRel C` in a pre-nilspace `(X, C)`, equipped with the
induced cubespace structure, is a nilspace. -/
theorem isNilspace_induced_component (C : Cubespace X) [IsPreNilspace C] (x₀ : X) :
    IsNilspace (C.induced {y | edgeRel C x₀ y}) where
  complete {m} q' hq' := by
    let qamb' : {v : Fin (m + 1) → Bool // v ≠ one (m + 1)} → X := fun p ↦ (q' p).1
    have hqamb' : IsCorner C qamb' := fun i ↦ hq' i
    obtain ⟨q, hq, ha⟩ := IsPreNilspace.complete qamb' hqamb'
    have hmem : ∀ v, edgeRel C x₀ (q v) := by
      intro v
      by_cases hv : v = one (m + 1)
      · subst hv
        have h0_mem : edgeRel C x₀ (q (zero (m + 1))) := by
          have hne01 : zero (m + 1) ≠ one (m + 1) := zero_ne_one (Nat.succ_pos m)
          have hz := ha (zero (m + 1)) hne01
          change edgeRel C x₀ (q (zero (m + 1)))
          rw [hz]
          exact (q' ⟨zero (m + 1), hne01⟩).2
        have h01 : edgeRel C (q (zero (m + 1))) (q (one (m + 1))) := by
          rw [edgeRel_def]
          let φ : DiscreteCube.Hom 1 (m + 1) :=
            ⟨fun b _ ↦ b 0, isMorph_iff.mpr fun _ ↦ Or.inr ⟨0, false, fun _ ↦ by simp⟩⟩
          have hcomp := C.cubes_comp φ hq
          convert hcomp using 1
          ext b
          cases hb : b 0 <;> simp [φ, hb] <;> rfl
        exact (equivalence_edgeRel C).trans h0_mem h01
      · have heqv := ha v hv
        change edgeRel C x₀ (q v)
        rw [heqv]
        exact (q' ⟨v, hv⟩).2
    refine ⟨fun v ↦ ⟨q v, hmem v⟩, hq, fun v hv ↦ Subtype.ext (ha v hv)⟩
  ergodic := Set.eq_univ_of_forall fun q ↦ by
    have h0 : edgeRel C x₀ (q (zero 1)).1 := (q (zero 1)).2
    have h1 : edgeRel C x₀ (q (one 1)).1 := (q (one 1)).2
    have h01 : edgeRel C (q (zero 1)).1 (q (one 1)).1 :=
      (equivalence_edgeRel C).trans ((equivalence_edgeRel C).symm h0) h1
    rw [mem_cubes_induced_iff]
    rw [edgeRel_def] at h01
    convert h01 using 1
    ext v
    have hv : v = (if v 0 then one 1 else zero 1) := by
      ext i; rw [Fin.eq_zero i]; cases v 0 <;> rfl
    conv_lhs => rw [hv]
    cases v 0 <;> rfl

end ConcatAndComponents

end PaperLib.Nilspace.Cubespace
