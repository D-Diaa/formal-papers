module

public import PaperLib.LinearAlgebra.LeonardPair.AskeyWilsonRelations

/-!
# Converse Characterization of Leonard Pairs from the Askey–Wilson Relations

Converse equivalence theorem establishing that every irreducible pair $(A, A^*)$ of
multiplicity-free endomorphisms on a finite-positive-dimensional $K$-vector space $V$ satisfying an
Askey–Wilson relation pair with non-root-of-unity parameter $\beta = q + q^{-1}$ ($q \neq 0$,
$q^n \neq 1$ for $n \ge 1$) is a Leonard pair, together with a nontrivial reducibility sharpness
witness on $\mathbb{Q}^2$.

## Main declarations

- `Module.End.formsLeonardPair_of_isAskeyWilsonRelationPair_ext`,
  `Module.End.formsLeonardPair_of_isAskeyWilsonRelationPair`.
- `Module.End.exists_not_formsLeonardPair_of_reducible_askeyWilson`.
-/

@[expose] public section

open Finset Polynomial

namespace Module.End

section Converse

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma card_askeyWilson_neighbors_le_two {n : ℕ} [DecidableEq K]
    (β γ ϱ : K) {θ : Fin n → K} (hθ : Function.Injective θ) (j : Fin n) :
    (Finset.univ.filter
      (fun i : Fin n ↦ i ≠ j ∧ askeyWilsonPoly β γ ϱ (θ i) (θ j) = 0)).card ≤ 2 := by
  let S := Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ askeyWilsonPoly β γ ϱ (θ i) (θ j) = 0)
  let Q : K[X] := X ^ 2 + (-C (β * θ j + γ) * X + C ((θ j) ^ 2 - γ * θ j - ϱ))
  have hlin_deg :
      (-C (β * θ j + γ) * X + C ((θ j) ^ 2 - γ * θ j - ϱ)).degree < (X ^ 2 : K[X]).degree := by
    have hdX2 : (X ^ 2 : K[X]).degree = 2 := degree_X_pow 2
    rw [hdX2]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · rw [neg_mul, degree_neg]
      exact lt_of_le_of_lt (degree_C_mul_X_le _) (by decide)
    · exact lt_of_le_of_lt degree_C_le (by decide)
  have hQ_deg : Q.degree = 2 := by
    dsimp only [Q]
    rw [degree_add_eq_left_of_degree_lt hlin_deg, degree_X_pow]
    rfl
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, degree_zero] at hQ_deg; exact absurd hQ_deg (by decide)
  have hQ_nat : Q.natDegree = 2 := natDegree_eq_of_degree_eq_some hQ_deg
  have hsub : S.image θ ⊆ Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hP : askeyWilsonPoly β γ ϱ (θ i) (θ j) = 0 := (Finset.mem_filter.mp hi).2.2
    rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot.def]
    dsimp only [Q]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_neg, eval_C]
    rw [askeyWilsonPoly_def] at hP
    linear_combination hP
  calc
    S.card = (S.image θ).card := (Finset.card_image_of_injective S hθ).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := card_roots' Q
    _ = 2 := hQ_nat

private lemma no_periodic_askeyWilson_cycle {L : Type*} [Field L] [Algebra K L]
    {β γ ϱ : K} {q : L} (hq₀ : q ≠ 0) (hqβ : q + q⁻¹ = algebraMap K L β)
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    {m : ℕ} (hm : 3 ≤ m) {c : ℕ → K}
    (hper : ∀ r : ℕ, c (r + m) = c r)
    (hne01 : c 0 ≠ c 1)
    (hne2 : ∀ r : ℕ, c r ≠ c (r + 2))
    (hP : ∀ r : ℕ, askeyWilsonPoly β γ ϱ (c r) (c (r + 1)) = 0) : False := by
  have hrec : ∀ r : ℕ, c r - β * c (r + 1) + c (r + 2) = γ := by
    intro r
    have hdiff := askeyWilsonPoly_sub_askeyWilsonPoly β γ ϱ (c r) (c (r + 1)) (c (r + 2))
    rw [hP r, hP (r + 1), sub_self] at hdiff
    have h0 := (mul_eq_zero.mp hdiff.symm).resolve_left (sub_ne_zero.mpr (hne2 r))
    linear_combination h0
  let δ : ℕ → L := fun r ↦ algebraMap K L (c (r + 1) - c r)
  have hδ_per : ∀ r : ℕ, δ (r + m) = δ r := by
    intro r
    dsimp only [δ]
    have h1 : r + m + 1 = r + 1 + m := by omega
    rw [h1, hper (r + 1), hper r]
  have hδ0_ne : δ 0 ≠ 0 := by
    dsimp only [δ]
    rw [map_ne_zero_iff _ (RingHom.injective (algebraMap K L))]
    exact sub_ne_zero.mpr hne01.symm
  have hδ_rec : ∀ r : ℕ, δ r - (q + q⁻¹) * δ (r + 1) + δ (r + 2) = 0 := by
    intro r
    have hr1 := hrec r
    have hr2 := hrec (r + 1)
    have hsub : (c (r + 1) - c r) - β * (c (r + 2) - c (r + 1)) +
        (c (r + 3) - c (r + 2)) = 0 := by
      linear_combination hr2 - hr1
    have hmap := congr_arg (algebraMap K L) hsub
    simp only [δ]
    simp only [map_add, map_sub, map_mul, map_zero, ← hqβ] at hmap ⊢
    exact hmap
  let u : ℕ → L := fun r ↦ δ (r + 1) - q * δ r
  have hu_step : ∀ r : ℕ, u r = q * u (r + 1) := by
    intro r
    dsimp only [u]
    have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq₀
    have hr := hδ_rec r
    linear_combination -q * hr - δ (r + 1) * hqq
  have hu_pow : ∀ k : ℕ, u 0 = q ^ k * u k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, hu_step k, pow_succ, mul_assoc]
  have hu_m : u m = u 0 := by
    dsimp only [u]
    have hm0 : 0 + m = m := Nat.zero_add m
    have hm1 : 1 + m = m + 1 := Nat.add_comm 1 m
    rw [← hm1, hδ_per 1, ← hm0, hδ_per 0]
  have hu0 : u 0 = 0 := by
    have hpm := hu_pow m
    rw [hu_m] at hpm
    have hmul : (q ^ m - 1) * u 0 = 0 := by linear_combination -hpm
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hq m (by omega)))
  have hu_all : ∀ k : ℕ, u k = 0 := by
    intro k
    have hpk := hu_pow k
    rw [hu0] at hpk
    exact (mul_eq_zero.mp hpk.symm).resolve_left (pow_ne_zero k hq₀)
  have hδ_pow : ∀ k : ℕ, δ k = q ^ k * δ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have huk : δ (k + 1) - q * δ k = 0 := hu_all k
      have hk1 : δ (k + 1) = q * δ k := sub_eq_zero.mp huk
      rw [hk1, ih, pow_succ', mul_assoc]
  have hδm := hδ_pow m
  have hm0 : 0 + m = m := Nat.zero_add m
  rw [← hm0, hδ_per 0] at hδm
  have hmul : (q ^ m - 1) * δ 0 = 0 := by linear_combination -hδm
  exact hδ0_ne ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hq m (by omega))))

private lemma extend_unextendable_chain {n : ℕ} (adj : Fin n → Fin n → Prop) :
    ∀ (fuel : ℕ) (L : List (Fin n)), L ≠ [] → L.Nodup →
      L.IsChain adj → n - L.length ≤ fuel →
      ∃ L' : List (Fin n), ∃ hne' : L' ≠ [], L'.Nodup ∧ L'.IsChain adj ∧
        (∀ y : Fin n, y ∉ L' → ¬ adj y (L'.head hne')) ∧
        (∀ y : Fin n, y ∉ L' → ¬ adj (L'.getLast hne') y) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro L hne hnodup hchain hfuel
    have hlen_le : L.length ≤ n := by
      simpa using List.Nodup.length_le_card hnodup
    have hlen_eq : L.length = n := by omega
    have hfull : ∀ y : Fin n, y ∈ L := by
      intro y
      have hcard : L.toFinset.card = Fintype.card (Fin n) := by
        rw [List.toFinset_card_of_nodup hnodup, hlen_eq, Fintype.card_fin]
      have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card L.toFinset hcard
      exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ y)
    exact ⟨L, hne, hnodup, hchain,
      fun y hy ↦ absurd (hfull y) hy,
      fun y hy ↦ absurd (hfull y) hy⟩
  | succ fuel ih =>
    intro L hne hnodup hchain hfuel
    by_cases hleft : ∃ y : Fin n, y ∉ L ∧ adj y (L.head hne)
    · rcases hleft with ⟨y, hy_not, hadj⟩
      let L₁ := y :: L
      have hne₁ : L₁ ≠ [] := List.cons_ne_nil y L
      have hnodup₁ : L₁.Nodup := List.nodup_cons.mpr ⟨hy_not, hnodup⟩
      have hchain₁ : L₁.IsChain adj := by
        cases L with
        | nil => exact absurd rfl hne
        | cons x xs =>
          exact List.isChain_cons_cons.mpr ⟨hadj, hchain⟩
      have hlt : L.length < n := by
        have hsub : L.toFinset ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          exact ⟨y, Finset.mem_univ y, List.mem_toFinset.not.mpr hy_not⟩
        have hc := Finset.card_lt_card hsub
        simpa [List.toFinset_card_of_nodup hnodup] using hc
      exact ih L₁ hne₁ hnodup₁ hchain₁ (by simp [L₁]; omega)
    · by_cases hright : ∃ y : Fin n, y ∉ L ∧ adj (L.getLast hne) y
      · rcases hright with ⟨y, hy_not, hadj⟩
        let L₁ := L ++ [y]
        have hne₁ : L₁ ≠ [] := by simp [L₁]
        have hnodup₁ : L₁.Nodup := by
          rw [List.nodup_append]
          refine ⟨hnodup, List.nodup_singleton y, fun a ha b hb hab ↦ ?_⟩
          rw [hab, List.mem_singleton.mp hb] at ha
          exact hy_not ha
        have hchain₁ : L₁.IsChain adj :=
          List.IsChain.append hchain (List.isChain_singleton y) fun x hx z hz ↦ by
            have hx' : x = L.getLast hne := by
              rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
              exact hx.symm
            have hz' : z = y := by
              rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
              exact hz.symm
            subst hx'; subst hz'
            exact hadj
        have hlt : L.length < n := by
          have hsub : L.toFinset ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
            exact ⟨y, Finset.mem_univ y, List.mem_toFinset.not.mpr hy_not⟩
          have hc := Finset.card_lt_card hsub
          simpa [List.toFinset_card_of_nodup hnodup] using hc
        exact ih L₁ hne₁ hnodup₁ hchain₁ (by simp [L₁]; omega)
      · push Not at hleft hright
        exact ⟨L, hne, hnodup, hchain, hleft, hright⟩

private lemma exists_path_perm {d : ℕ}
    (adj : Fin (d + 1) → Fin (d + 1) → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x)
    (hirr_refl : ∀ x, ¬ adj x x)
    (hdeg : ∀ x, (Finset.univ.filter (adj x)).card ≤ 2)
    (hacyc : ∀ (m : ℕ) (hm : 3 ≤ m) (f : Fin m → Fin (d + 1)),
      Function.Injective f →
      (∀ r : ℕ, adj (f ⟨r % m, Nat.mod_lt r (by omega)⟩)
        (f ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩)) → False)
    (hconn : ∀ S : Finset (Fin (d + 1)), S.Nonempty → S ≠ Finset.univ →
      ∃ x ∈ S, ∃ y ∉ S, adj x y) :
    ∃ σ : Fin (d + 1) ≃ Fin (d + 1),
      ∀ r s : Fin (d + 1), adj (σ r) (σ s) → |(r : ℤ) - (s : ℤ)| = 1 := by
  rcases extend_unextendable_chain adj (d + 1) [0] (List.cons_ne_nil 0 [])
    (List.nodup_singleton 0) (List.isChain_singleton 0) (by simp) with
    ⟨L, hne, hnodup, hchain, hno_left, hno_right⟩
  have hlen_pos : 0 < L.length := List.length_pos_iff.mpr hne
  let g : Fin L.length → Fin (d + 1) := fun r ↦ L[r.val]
  have hg_inj : Function.Injective g := fun r s hrs ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hrs)
  have hg_step : ∀ (r : ℕ) (hr : r + 1 < L.length),
      adj (g ⟨r, by omega⟩) (g ⟨r + 1, hr⟩) := fun r hr ↦
    List.IsChain.getElem hchain r hr
  have no_chord : ∀ (a b : ℕ) (hb : b < L.length) (hab : a + 2 ≤ b),
      ¬ adj (g ⟨a, by omega⟩) (g ⟨b, hb⟩) := by
    intro a b hb hab hadj_ab
    let m := b - a + 1
    have hm3 : 3 ≤ m := by omega
    let f : Fin m → Fin (d + 1) := fun t ↦ g ⟨a + t.val, by omega⟩
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ ht
      have hidx := Fin.val_eq_of_eq (hg_inj ht)
      exact Fin.ext (by dsimp [f] at hidx; omega)
    refine hacyc m hm3 f hf_inj fun r ↦ ?_
    let u := r % m
    have hu_lt : u < m := Nat.mod_lt r (by omega)
    by_cases hu_last : u + 1 = m
    · have hr1_mod : (r + 1) % m = 0 := by
        rw [← Nat.mod_add_mod, show r % m + 1 = m from hu_last, Nat.mod_self]
      have hfu : f ⟨u, hu_lt⟩ = g ⟨b, hb⟩ := by
        dsimp only [f]; congr 1; apply Fin.ext; simp; omega
      have hf0 : f ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩ = g ⟨a, by omega⟩ := by
        dsimp only [f]; congr 1; apply Fin.ext; simp [hr1_mod]
      rw [hfu, hf0]
      exact hsym _ _ hadj_ab
    · have hu1_lt : u + 1 < m := by omega
      have hr1_mod : (r + 1) % m = u + 1 := by
        rw [← Nat.mod_add_mod]
        exact Nat.mod_eq_of_lt hu1_lt
      have hfu : f ⟨u, hu_lt⟩ = g ⟨a + u, by omega⟩ := rfl
      have hfu1 : f ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩ = g ⟨a + u + 1, by omega⟩ := by
        dsimp only [f]; congr 1; apply Fin.ext; simp only [hr1_mod]; omega
      rw [hfu, hfu1]
      exact hg_step (a + u) (by omega)
  have hhead_eq : L.head hne = g ⟨0, hlen_pos⟩ := List.head_eq_getElem_zero hne
  have hlast_eq : L.getLast hne = g ⟨L.length - 1, by omega⟩ := List.getLast_eq_getElem hne
  have hclosed : ∀ r : Fin L.length, ∀ y : Fin (d + 1), adj (g r) y → y ∈ L := by
    intro r y hadj
    by_contra hy_not
    by_cases hr0 : (r : ℕ) = 0
    · have hg0 : g r = L.head hne := by
        rw [hhead_eq]; congr 1; exact Fin.ext hr0
      rw [hg0] at hadj
      exact hno_left y hy_not (hsym _ _ hadj)
    · by_cases hrlast : (r : ℕ) = L.length - 1
      · have hgl : g r = L.getLast hne := by
          rw [hlast_eq]; congr 1; exact Fin.ext hrlast
        rw [hgl] at hadj
        exact hno_right y hy_not hadj
      · let rm1 : Fin L.length := ⟨(r : ℕ) - 1, by omega⟩
        let rp1 : Fin L.length := ⟨(r : ℕ) + 1, by have := r.isLt; omega⟩
        have hadj1 : adj (g r) (g rm1) := by
          have hs := hg_step ((r : ℕ) - 1) (by have := r.isLt; omega)
          have heq : (⟨(r : ℕ) - 1 + 1, by have := r.isLt; omega⟩ : Fin L.length) = r := by
            apply Fin.ext; simp only; omega
          rw [heq] at hs
          exact hsym _ _ hs
        have hadj2 : adj (g r) (g rp1) := hg_step r (by have := r.isLt; omega)
        have hmem1 : g rm1 ∈ L := List.getElem_mem _
        have hmem2 : g rp1 ∈ L := List.getElem_mem _
        have hne12 : g rm1 ≠ g rp1 := hg_inj.ne (by
          intro heq; have := congr_arg Fin.val heq; simp only [rm1, rp1] at this; omega)
        have hney1 : y ≠ g rm1 := fun h ↦ hy_not (h ▸ hmem1)
        have hney2 : y ≠ g rp1 := fun h ↦ hy_not (h ▸ hmem2)
        let T : Finset (Fin (d + 1)) := {y, g rm1, g rp1}
        have hT_sub : T ⊆ Finset.univ.filter (adj (g r)) := by
          intro z hz
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_filter]
          rcases hz with rfl | rfl | rfl
          · exact ⟨Finset.mem_univ _, hadj⟩
          · exact ⟨Finset.mem_univ _, hadj1⟩
          · exact ⟨Finset.mem_univ _, hadj2⟩
        have hT_card : T.card = 3 := by
          simp [T, hney1, hney2, hne12]
        have hle := (Finset.card_le_card hT_sub).trans (hdeg (g r))
        omega
  have huniv : L.toFinset = Finset.univ := by
    by_contra hne_univ
    have hnonemp : L.toFinset.Nonempty := ⟨L.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
    rcases hconn L.toFinset hnonemp hne_univ with ⟨x, hx, y, hy, hadj⟩
    rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hx) with ⟨idx, hidx, rfl⟩
    exact hy (List.mem_toFinset.mpr (hclosed ⟨idx, hidx⟩ y hadj))
  have hlen_eq : L.length = d + 1 := by
    have hc := congr_arg Finset.card huniv
    simpa [List.toFinset_card_of_nodup hnodup] using hc
  let g' : Fin (d + 1) → Fin (d + 1) := fun r ↦ g (r.cast hlen_eq.symm)
  have hg'_inj : Function.Injective g' := fun r s hrs ↦
    Fin.ext (by simpa using congr_arg Fin.val (hg_inj hrs))
  let σ : Fin (d + 1) ≃ Fin (d + 1) :=
    Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hg'_inj)
  refine ⟨σ, fun r s hadj ↦ ?_⟩
  have hne_rs : r ≠ s := fun h ↦ hirr_refl (σ r) (h ▸ hadj)
  rcases lt_or_gt_of_ne hne_rs with hlt | hgt
  · by_contra hdist
    have hab : (r : ℕ) + 2 ≤ (s : ℕ) := by
      have : (r : ℕ) < s := hlt
      rw [abs_of_neg (by omega)] at hdist
      omega
    exact no_chord r s (by rw [hlen_eq]; exact s.isLt) hab hadj
  · by_contra hdist
    have hab : (s : ℕ) + 2 ≤ (r : ℕ) := by
      have : (s : ℕ) < r := hgt
      rw [abs_of_nonneg (by omega)] at hdist
      omega
    exact no_chord s r (by rw [hlen_eq]; exact r.isLt) hab (hsym _ _ hadj)

private lemma mod_ne_add_two_mod {m : ℕ} (hm : 3 ≤ m) (r : ℕ) :
    r % m ≠ (r + 2) % m := by
  let u := r % m
  have hu : u < m := Nat.mod_lt r (by omega)
  by_cases h1 : u + 2 < m
  · have heq : (r + 2) % m = u + 2 := by
      rw [← Nat.mod_add_mod]
      exact Nat.mod_eq_of_lt h1
    rw [heq]; change u ≠ u + 2; omega
  · by_cases h2 : u + 2 = m
    · have heq : (r + 2) % m = 0 := by
        rw [← Nat.mod_add_mod, show r % m + 2 = m from h2, Nat.mod_self]
      rw [heq]; change u ≠ 0; omega
    · have h3 : u + 1 = m := by omega
      have heq : (r + 2) % m = 1 := by
        rw [← Nat.mod_add_mod, show r % m + 2 = 1 + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [heq]; change u ≠ 1; omega

private lemma askeyWilsonPoly_mul_toMatrix_eq_zero {n : ℕ}
    {b₁ : Module.Basis (Fin n) K V} {A Astar : Module.End K V}
    (hb₁_diag : (LinearMap.toMatrix b₁ b₁ A).IsDiag)
    (hb₁_inj : Function.Injective (fun i : Fin n ↦ LinearMap.toMatrix b₁ b₁ A i i))
    {β γ ϱ γstar ω η : K}
    (hAW1 : IsAskeyWilsonRelation A Astar β γ ϱ γstar ω η)
    {i j : Fin n} (hij : i ≠ j) :
    askeyWilsonPoly β γ ϱ
        (LinearMap.toMatrix b₁ b₁ A i i) (LinearMap.toMatrix b₁ b₁ A j j) *
      LinearMap.toMatrix b₁ b₁ Astar i j = 0 := by
  let θ : Fin n → K := fun k ↦ LinearMap.toMatrix b₁ b₁ A k k
  have hθ_inj : Function.Injective θ := hb₁_inj
  have hact₁ : ∀ k : Fin n, A (b₁ k) = θ k • b₁ k := apply_basis_of_isDiag hb₁_diag
  let E := primitiveIdempotent A θ
  have hsand : ∀ T : Module.End K V, (E i * T * E j) (b₁ j) =
      LinearMap.toMatrix b₁ b₁ T i j • b₁ i := by
    intro T
    rw [mul_apply_eq_comp, mul_apply_eq_comp,
      primitiveIdempotent_apply_eigenbasis hθ_inj hact₁ j j,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hTj : T (b₁ j) = ∑ m : Fin n, LinearMap.toMatrix b₁ b₁ T m j • b₁ m := by
      conv_lhs => rw [← b₁.sum_repr (T (b₁ j))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← LinearMap.toMatrix_apply]
    rw [hTj, map_sum, Finset.sum_eq_single i]
    · dsimp only [E]
      rw [map_smul, primitiveIdempotent_apply_eigenbasis hθ_inj hact₁]
      simp
    · intro m _ hmi
      dsimp only [E]
      rw [map_smul, primitiveIdempotent_apply_eigenbasis hθ_inj hact₁]
      simp [hmi.symm]
    · simp
  have hEA : E i * A = θ i • E i := primitiveIdempotent_mul hθ_inj hact₁ i
  have hAE : A * E j = θ j • E j := mul_primitiveIdempotent hθ_inj hact₁ j
  have hEA2 : E i * A ^ 2 = (θ i) ^ 2 • E i := by
    rw [sq, ← mul_assoc, hEA, Algebra.smul_mul_assoc, hEA, smul_smul, ← sq]
  have hA2E : A ^ 2 * E j = (θ j) ^ 2 • E j := by
    rw [sq, mul_assoc, hAE, Algebra.mul_smul_comm, hAE, smul_smul, ← sq]
  have hEij : E i * E j = 0 := by
    dsimp only [E]
    rw [primitiveIdempotent_mul_primitiveIdempotent hθ_inj hact₁]
    simp [hij]
  have hLHS : E i * tridiagonalExpr A Astar β γ ϱ * E j =
      askeyWilsonPoly β γ ϱ (θ i) (θ j) • (E i * Astar * E j) := by
    rw [tridiagonalExpr_def, askeyWilsonPoly_def]
    have t1 : E i * (A ^ 2 * Astar) * E j = (θ i) ^ 2 • (E i * Astar * E j) := by
      rw [← mul_assoc, hEA2, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
    have t2 : E i * (β • (A * Astar * A)) * E j =
        (β * θ i * θ j) • (E i * Astar * E j) := by
      calc
        E i * (β • (A * Astar * A)) * E j
            = β • ((E i * A) * Astar * (A * E j)) := by
              simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
        _ = (β * θ i * θ j) • (E i * Astar * E j) := by
              rw [hEA, hAE]
              simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
              ring_nf
    have t3 : E i * (Astar * A ^ 2) * E j = (θ j) ^ 2 • (E i * Astar * E j) := by
      calc
        E i * (Astar * A ^ 2) * E j = E i * Astar * (A ^ 2 * E j) := by simp only [mul_assoc]
        _ = (θ j) ^ 2 • (E i * Astar * E j) := by rw [hA2E, Algebra.mul_smul_comm]
    have t4 : E i * (γ • (A * Astar + Astar * A)) * E j =
        (γ * (θ i + θ j)) • (E i * Astar * E j) := by
      have t4a : E i * (A * Astar) * E j = θ i • (E i * Astar * E j) := by
        rw [← mul_assoc, hEA, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
      have t4b : E i * (Astar * A) * E j = θ j • (E i * Astar * E j) := by
        calc
          E i * (Astar * A) * E j = E i * Astar * (A * E j) := by simp only [mul_assoc]
          _ = θ j • (E i * Astar * E j) := by rw [hAE, Algebra.mul_smul_comm]
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, t4a, t4b,
        ← add_smul, smul_smul]
    have t5 : E i * (ϱ • Astar) * E j = ϱ • (E i * Astar * E j) := by
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    simp only [mul_sub, sub_mul, mul_add, add_mul, t1, t2, t3, t4, t5, ← sub_smul, ← add_smul]
  have hRHS : E i * (γstar • A ^ 2 + ω • A + algebraMap K (Module.End K V) η) * E j = 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      hEA2, hEA, hEij, smul_zero, add_zero]
  have heq := congr_arg (fun T ↦ (E i * T * E j) (b₁ j))
    (isAskeyWilsonRelation_def A Astar β γ ϱ γstar ω η |>.mp hAW1)
  rw [hLHS, hRHS, LinearMap.smul_apply, hsand Astar, smul_smul, LinearMap.zero_apply] at heq
  exact (smul_eq_zero.mp heq).resolve_right (b₁.ne_zero i)

private lemma exists_offDiag_ne_zero_of_joint_irreducible {n : ℕ}
    {b₁ : Module.Basis (Fin n) K V} {A Astar : Module.End K V}
    (hb₁_diag : (LinearMap.toMatrix b₁ b₁ A).IsDiag)
    (hirr : ∀ W : Submodule K V, W ≠ ⊥ → W ≠ ⊤ →
      (∀ w ∈ W, A w ∈ W) → (∀ w ∈ W, Astar w ∈ W) → False)
    {S : Finset (Fin n)} (hS_ne : S.Nonempty) (hS_univ : S ≠ Finset.univ) :
    ∃ j ∈ S, ∃ i ∉ S, LinearMap.toMatrix b₁ b₁ Astar i j ≠ 0 := by
  classical
  have hact₁ : ∀ k : Fin n, A (b₁ k) = LinearMap.toMatrix b₁ b₁ A k k • b₁ k :=
    apply_basis_of_isDiag hb₁_diag
  by_contra hclosed
  push Not at hclosed
  let W : Submodule K V := Submodule.span K (b₁ '' (S : Set (Fin n)))
  have hW_ne_bot : W ≠ ⊥ := by
    rcases hS_ne with ⟨j, hj⟩
    intro hbot
    have hmem : b₁ j ∈ W := Submodule.subset_span ⟨j, hj, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact b₁.ne_zero j hmem
  have hW_ne_top : W ≠ ⊤ := by
    have hex : ∃ i : Fin n, i ∉ S := by
      by_contra hall
      push Not at hall
      exact hS_univ (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨i, hi⟩
    intro htop
    have hmem : b₁ i ∈ W := htop ▸ Submodule.mem_top
    have hcoord0 : ∀ w ∈ W, (b₁.repr w) i = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, hj, rfl⟩
        have hij : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [b₁.repr_self, hij]
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    have h1 := hcoord0 (b₁ i) hmem
    simp [b₁.repr_self] at h1
  have hAW : ∀ w ∈ W, A w ∈ W := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, hj, rfl⟩
      rw [hact₁ j]
      exact W.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact W.smul_mem c hx
  have hAsW : ∀ w ∈ W, Astar w ∈ W := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, hj, rfl⟩
      have hAsj : Astar (b₁ j) = ∑ i : Fin n, LinearMap.toMatrix b₁ b₁ Astar i j • b₁ i := by
        conv_lhs => rw [← b₁.sum_repr (Astar (b₁ j))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← LinearMap.toMatrix_apply]
      rw [hAsj]
      refine W.sum_mem fun i _ ↦ ?_
      by_cases hiS : i ∈ S
      · exact W.smul_mem _ (Submodule.subset_span ⟨i, hiS, rfl⟩)
      · rw [hclosed j hj i hiS, zero_smul]
        exact W.zero_mem
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact W.smul_mem c hx
  exact hirr W hW_ne_bot hW_ne_top hAW hAsW

private lemma exists_isLeonardBasis_of_one_askeyWilson {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K V] {d : ℕ} (b₀ : Module.Basis (Fin (d + 1)) K V)
    {A Astar : Module.End K V}
    {β γ ϱ γstar ω η : K}
    (hAW1 : IsAskeyWilsonRelation A Astar β γ ϱ γstar ω η)
    {q : L} (hq₀ : q ≠ 0) (hqβ : q + q⁻¹ = algebraMap K L β)
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (hA : A.HasSimpleSpectrum)
    (hirr : ∀ W : Submodule K V, W ≠ ⊥ → W ≠ ⊤ →
      (∀ w ∈ W, A w ∈ W) → (∀ w ∈ W, Astar w ∈ W) → False) :
    ∃ b : Module.Basis (Fin (d + 1)) K V, IsLeonardBasis A Astar b := by
  classical
  rcases hA.exists_diag_basis b₀ with ⟨b₁, hb₁_diag, hb₁_inj⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨b₁, hb₁_diag, Matrix.isIrredTridiagonal_fin_one _⟩
  let θ : Fin (d + 1) → K := fun i ↦ LinearMap.toMatrix b₁ b₁ A i i
  let Mstar := LinearMap.toMatrix b₁ b₁ Astar
  have hP_off : ∀ i j : Fin (d + 1), i ≠ j →
      askeyWilsonPoly β γ ϱ (θ i) (θ j) * Mstar i j = 0 :=
    fun _ _ hij ↦ askeyWilsonPoly_mul_toMatrix_eq_zero hb₁_diag hb₁_inj hAW1 hij
  have hcut : ∀ S : Finset (Fin (d + 1)), S.Nonempty → S ≠ Finset.univ →
      ∃ j ∈ S, ∃ i ∉ S, Mstar i j ≠ 0 :=
    fun _ hS_ne hS_univ ↦ exists_offDiag_ne_zero_of_joint_irreducible hb₁_diag hirr hS_ne hS_univ
  let adj : Fin (d + 1) → Fin (d + 1) → Prop :=
    fun i j ↦ i ≠ j ∧ askeyWilsonPoly β γ ϱ (θ i) (θ j) = 0
  have hsym : ∀ x y, adj x y → adj y x := fun x y ⟨hne, hP⟩ ↦
    ⟨hne.symm, by rw [askeyWilsonPoly_comm]; exact hP⟩
  have hirr_refl : ∀ x, ¬ adj x x := fun x ⟨hne, _⟩ ↦ hne rfl
  have hdeg : ∀ j, (Finset.univ.filter (adj j)).card ≤ 2 := by
    intro j
    have heq : Finset.univ.filter (adj j) =
        Finset.univ.filter (fun i ↦ i ≠ j ∧ askeyWilsonPoly β γ ϱ (θ i) (θ j) = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj, ne_comm,
        askeyWilsonPoly_comm β γ ϱ (θ j) (θ i)]
    rw [heq]
    exact card_askeyWilson_neighbors_le_two β γ ϱ hb₁_inj j
  have hacyc : ∀ (m : ℕ) (hm : 3 ≤ m) (f : Fin m → Fin (d + 1)),
      Function.Injective f →
      (∀ r : ℕ, adj (f ⟨r % m, Nat.mod_lt r (by omega)⟩)
        (f ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩)) → False := by
    intro m hm f hf_inj hstep
    let c : ℕ → K := fun r ↦ θ (f ⟨r % m, Nat.mod_lt r (by omega)⟩)
    have hper : ∀ r : ℕ, c (r + m) = c r := by
      intro r; dsimp only [c]; congr 2; apply Fin.ext; simp [Nat.add_mod_right]
    have hne01 : c 0 ≠ c 1 := by
      dsimp only [c]
      refine hb₁_inj.ne (hf_inj.ne fun heq ↦ ?_)
      have hv := congr_arg Fin.val heq
      simp only [Nat.zero_mod, Nat.mod_eq_of_lt (show 1 < m by omega)] at hv
      omega
    have hne2 : ∀ r : ℕ, c r ≠ c (r + 2) := by
      intro r
      dsimp only [c]
      refine hb₁_inj.ne (hf_inj.ne fun heq ↦ ?_)
      exact mod_ne_add_two_mod hm r (congr_arg Fin.val heq)
    have hPc : ∀ r : ℕ, askeyWilsonPoly β γ ϱ (c r) (c (r + 1)) = 0 :=
      fun r ↦ (hstep r).2
    exact no_periodic_askeyWilson_cycle hq₀ hqβ hq hm hper hne01 hne2 hPc
  have hconn : ∀ S : Finset (Fin (d + 1)), S.Nonempty → S ≠ Finset.univ →
      ∃ x ∈ S, ∃ y ∉ S, adj x y := by
    intro S hS_ne hS_univ
    rcases hcut S hS_ne hS_univ with ⟨j, hj, i, hi, hMne⟩
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    have hP0 := (mul_eq_zero.mp (hP_off i j hij)).resolve_right hMne
    exact ⟨j, hj, i, hi, hsym i j ⟨hij, hP0⟩⟩
  rcases exists_path_perm adj hsym hirr_refl hdeg hacyc hconn with ⟨σ, hσ_path⟩
  let b : Module.Basis (Fin (d + 1)) K V := b₁.reindex σ.symm
  have htoMat : ∀ T : Module.End K V, ∀ r s : Fin (d + 1),
      LinearMap.toMatrix b b T r s = LinearMap.toMatrix b₁ b₁ T (σ r) (σ s) := by
    intro T r s
    simp [b, LinearMap.toMatrix_apply]
  refine ⟨b, ?_, ?_⟩
  · intro r s hrs
    rw [htoMat A r s]
    exact hb₁_diag (σ.injective.ne hrs)
  · refine ⟨Matrix.isTridiagonal_iff.mpr fun r s hrs ↦ ?_, fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
    · rw [htoMat Astar r s]
      by_contra hMne
      have hne_σ : σ r ≠ σ s := σ.injective.ne (by intro h; subst h; omega)
      have hP0 := (mul_eq_zero.mp (hP_off (σ r) (σ s) hne_σ)).resolve_right hMne
      have hd1 := hσ_path r s ⟨hne_σ, hP0⟩
      rcases hrs with h1 | h2
      · rw [abs_of_neg (by omega)] at hd1; omega
      · rw [abs_of_nonneg (by omega)] at hd1; omega
    · let S_ge : Finset (Fin (d + 1)) := Finset.univ.filter (fun t ↦ s ≤ t)
      let S_img : Finset (Fin (d + 1)) := S_ge.image σ
      have hne_S : S_img.Nonempty := ⟨σ s, Finset.mem_image_of_mem σ (by simp [S_ge])⟩
      have hnot_univ : S_img ≠ Finset.univ := by
        intro huniv
        have hr_mem : σ r ∈ S_img := huniv ▸ Finset.mem_univ _
        rcases Finset.mem_image.mp hr_mem with ⟨t, ht, ht_eq⟩
        have hrt : t = r := σ.injective ht_eq
        rw [hrt] at ht
        have hle : (s : ℕ) ≤ r := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp ht).2
        omega
      rcases hcut S_img hne_S hnot_univ with ⟨j', hj', i', hi', hMne⟩
      rcases Finset.mem_image.mp hj' with ⟨u, hu, rfl⟩
      let v := σ.symm i'
      have hiv : i' = σ v := (σ.apply_symm_apply i').symm
      rw [hiv] at hi' hMne
      have hu_ge : (s : ℕ) ≤ u := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hu).2
      have hv_lt : (v : ℕ) < s := by
        by_contra hv_ge
        apply hi'
        exact Finset.mem_image_of_mem σ
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.le_iff_val_le_val.mpr (by omega)⟩)
      have hne_vu : σ v ≠ σ u := σ.injective.ne (by intro h; subst h; omega)
      have hP0 := (mul_eq_zero.mp (hP_off (σ v) (σ u) hne_vu)).resolve_right hMne
      have hd1 := hσ_path v u ⟨hne_vu, hP0⟩
      rw [abs_of_neg (by omega)] at hd1
      have hvr : v = r := Fin.ext (by omega)
      have hus : u = s := Fin.ext (by omega)
      subst hvr; subst hus
      rw [htoMat Astar v u]
      exact hMne
    · let S_le : Finset (Fin (d + 1)) := Finset.univ.filter (fun t ↦ t ≤ s)
      let S_img : Finset (Fin (d + 1)) := S_le.image σ
      have hne_S : S_img.Nonempty := ⟨σ s, Finset.mem_image_of_mem σ (by simp [S_le])⟩
      have hnot_univ : S_img ≠ Finset.univ := by
        intro huniv
        have hr_mem : σ r ∈ S_img := huniv ▸ Finset.mem_univ _
        rcases Finset.mem_image.mp hr_mem with ⟨t, ht, ht_eq⟩
        have hrt : t = r := σ.injective ht_eq
        rw [hrt] at ht
        have hle : (r : ℕ) ≤ s := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp ht).2
        omega
      rcases hcut S_img hne_S hnot_univ with ⟨j', hj', i', hi', hMne⟩
      rcases Finset.mem_image.mp hj' with ⟨u, hu, rfl⟩
      let v := σ.symm i'
      have hiv : i' = σ v := (σ.apply_symm_apply i').symm
      rw [hiv] at hi' hMne
      have hu_le : (u : ℕ) ≤ s := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hu).2
      have hv_gt : (s : ℕ) < v := by
        by_contra hv_le
        apply hi'
        exact Finset.mem_image_of_mem σ
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.le_iff_val_le_val.mpr (by omega)⟩)
      have hne_vu : σ v ≠ σ u := σ.injective.ne (by intro h; subst h; omega)
      have hP0 := (mul_eq_zero.mp (hP_off (σ v) (σ u) hne_vu)).resolve_right hMne
      have hd1 := hσ_path v u ⟨hne_vu, hP0⟩
      rw [abs_of_nonneg (by omega)] at hd1
      have hvr : v = r := Fin.ext (by omega)
      have hus : u = s := Fin.ext (by omega)
      subst hvr; subst hus
      rw [htoMat Astar v u]
      exact hMne

/-- Converse characterization of Leonard pairs (extension-field parameter form): if $V$ has
finite positive dimension over $K$, $(A, A^*)$ satisfies both Askey–Wilson relations with
parameter $\beta = q + q^{-1}$ where $q \neq 0$ (in any field extension $L/K$) is not a root of
unity, both $A$ and $A^*$ are multiplicity-free, and $V$ admits no proper nonzero joint
$(A, A^*)$-invariant subspace, then $(A, A^*)$ is a Leonard pair on $V$. -/
theorem formsLeonardPair_of_isAskeyWilsonRelationPair_ext
    {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K V] [Nontrivial V]
    {A Astar : Module.End K V}
    {β γ γstar ϱ ϱstar ω η ηstar : K}
    (hAW : IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar)
    {q : L} (hq₀ : q ≠ 0) (hqβ : q + q⁻¹ = algebraMap K L β)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hA : A.HasSimpleSpectrum) (hAstar : Astar.HasSimpleSpectrum)
    (hirr : ∀ W : Submodule K V, W ≠ ⊥ → W ≠ ⊤ →
      (∀ w ∈ W, A w ∈ W) → (∀ w ∈ W, Astar w ∈ W) → False) :
    FormsLeonardPair A Astar := by
  have hpos : 0 < Module.finrank K V := Module.finrank_pos
  let d := Module.finrank K V - 1
  have hfin : Module.finrank K V = d + 1 := by omega
  let b₀ : Module.Basis (Fin (d + 1)) K V :=
    (Module.finBasis K V).reindex (finCongr hfin)
  rcases exists_isLeonardBasis_of_one_askeyWilson b₀ hAW.1 hq₀ hqβ hq hA hirr with ⟨b, hb⟩
  have hirr_symm : ∀ W : Submodule K V, W ≠ ⊥ → W ≠ ⊤ →
      (∀ w ∈ W, Astar w ∈ W) → (∀ w ∈ W, A w ∈ W) → False :=
    fun W h1 h2 hAsw hAw ↦ hirr W h1 h2 hAw hAsw
  rcases exists_isLeonardBasis_of_one_askeyWilson b₀ hAW.2 hq₀ hqβ hq hAstar hirr_symm with
    ⟨bstar, hbstar⟩
  exact formsLeonardPair_iff_exists_isLeonardBasis.mpr ⟨d, ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩

/-- Converse characterization of Leonard pairs over $K$ when $\beta = q + q^{-1}$ for a nonzero
non-root-of-unity $q \in K$. -/
theorem formsLeonardPair_of_isAskeyWilsonRelationPair
    [FiniteDimensional K V] [Nontrivial V]
    {A Astar : Module.End K V}
    {β γ γstar ϱ ϱstar ω η ηstar : K}
    (hAW : IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar)
    {q : K} (hq₀ : q ≠ 0) (hqβ : q + q⁻¹ = β)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hA : A.HasSimpleSpectrum) (hAstar : Astar.HasSimpleSpectrum)
    (hirr : ∀ W : Submodule K V, W ≠ ⊥ → W ≠ ⊤ →
      (∀ w ∈ W, A w ∈ W) → (∀ w ∈ W, Astar w ∈ W) → False) :
    FormsLeonardPair A Astar :=
  formsLeonardPair_of_isAskeyWilsonRelationPair_ext (L := K) hAW hq₀ hqβ hq hA hAstar hirr

/-- Joint-irreducibility sharpness witness: on `Fin 2 → ℚ`, the commuting diagonal
endomorphisms `diag(0, 1)` and `diag(0, 1)` are both multiplicity-free and satisfy the
Askey–Wilson relations for $\beta = 2 + 2^{-1} = 5/2$ ($q = 2$, not a root of unity), yet fail to
form a Leonard pair because `span {e₀}` is a proper nonzero joint invariant subspace. -/
theorem exists_not_formsLeonardPair_of_reducible_askeyWilson :
    ∃ (A Astar : Module.End ℚ (Fin 2 → ℚ)),
      IsAskeyWilsonRelationPair A Astar (5 / 2) (-1 / 2) (-1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 0 ∧
      ((2 : ℚ) ≠ 0 ∧ (2 : ℚ) + (2 : ℚ)⁻¹ = 5 / 2 ∧ ∀ n : ℕ, 0 < n → (2 : ℚ) ^ n ≠ 1) ∧
      A.HasSimpleSpectrum ∧ Astar.HasSimpleSpectrum ∧
      ¬ FormsLeonardPair A Astar := by
  let A : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' (Matrix.diagonal ![0, 1])
  have hmf : A.HasSimpleSpectrum := by
    apply hasSimpleSpectrum_of_isDiag_injective (Pi.basisFun ℚ (Fin 2))
    · rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
      exact Matrix.isDiag_diagonal _
    · intro i j hij
      rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hAW1 : IsAskeyWilsonRelation A A (5 / 2) (-1 / 2) (1 / 2) (-1 / 2) (1 / 2) 0 := by
    rw [isAskeyWilsonRelation_def, tridiagonalExpr_def]
    apply LinearMap.ext; intro v; ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, A, sq, mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one,
        one_apply_eq_self, Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring
  refine ⟨A, A, ⟨hAW1, hAW1⟩, ⟨by norm_num, by norm_num, fun n hn ↦ ?_⟩, hmf, hmf, ?_⟩
  · have hgt : (1 : ℚ) < (2 : ℚ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
    exact hgt.ne'
  · intro hLP
    rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hLP with ⟨d, ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩
    have hcard := b.indexEquiv (Pi.basisFun ℚ (Fin 2))
    have hd_pos : 0 < d := by
      have h2 : d + 1 = 2 :=
        Fintype.card_fin (d + 1) ▸ Fintype.card_fin 2 ▸ Fintype.card_congr hcard
      omega
    let f1 : Fin (d + 1) := ⟨1, by omega⟩
    have h1 := basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 1) (s := 0)
      (i := f1) (j := 0) (by simp [f1])
    have h2 := basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 0) (s := 1)
      (i := f1) (j := 0) (by simp [f1])
    simp only [pow_zero, mul_one, pow_one] at h1 h2
    have h1' : basisIdempotent A bstar f1 * (A * A) * basisIdempotent A bstar 0 =
        basisDiag A bstar 0 • (basisIdempotent A bstar f1 * A * basisIdempotent A bstar 0) := by
      simpa [mul_assoc] using h1
    have h2' : basisIdempotent A bstar f1 * (A * A) * basisIdempotent A bstar 0 =
        basisDiag A bstar f1 • (basisIdempotent A bstar f1 * A * basisIdempotent A bstar 0) := by
      simpa [mul_assoc] using h2
    have hdiff : (basisDiag A bstar 0 - basisDiag A bstar f1) •
        (basisIdempotent A bstar f1 * A * basisIdempotent A bstar 0) = 0 := by
      rw [sub_smul, ← h1', ← h2', sub_self]
    have heane := basisIdempotent_mul_ne_zero_of_dist_eq_one hb hbstar (i := f1) (j := 0)
      (by simp [f1])
    have hθs := injective_basisDiag_of_isLeonardBasis hbstar hb
    exact sub_ne_zero.mpr (hθs.ne (by intro h; have := congr_arg Fin.val h; simp [f1] at this))
      ((smul_eq_zero.mp hdiff).resolve_right heane)

end Converse

end Module.End
