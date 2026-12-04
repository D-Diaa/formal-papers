module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.UnstableLeafDensity

/-!
# Global Leaf Intersection on the Universal Cover

This module proves Link B of the Franks–Newhouse–Hiraide codimension-one global-product cover
theorem: using the density of deck orbits of unstable leaves
(`Dynamics.dense_deck_orbit_unstableSet`) together with a Sacksteder–Imanishi holonomy boundary
argument and one-dimensional intermediate value theorem, every stable leaf intersects every
unstable leaf on the universal cover `E`.

## Main declarations

- `Dynamics.global_leaf_intersection`: under the universal-cover lifting hypotheses of
  `Dynamics.admitsCodimensionOneGlobalProductCover_of_global_inter`, every stable leaf `W^s(ft, x)`
  intersects every unstable leaf `W^u(ft, y)`.
-/

open Filter Topology

namespace Dynamics

@[expose] public section

section LinkBHelpers

variable {E M : Type*} [MetricSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
variable {u : ℕ} {F : E ≃ₜ E} {lam ε r₀ : ℝ}

/-- On a single stable leaf `W^s(F, a)`, membership in `H_-(a)` forces `LeafLt z a`. -/
private lemma leafLt_of_mem_stableSet_and_unstableHalfNeg
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    {a z : E} (hzs : z ∈ stableSet F a) (hzneg : z ∈ unstableHalfNeg F hpos a) :
    LeafLt F hpos z a := by
  have hsp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
  obtain ⟨ea, hea0, hea_lt⟩ :=
    exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
  let tz := ea.symm ⟨z, hzs⟩
  have htz_eq : (ea tz : E) = z := congrArg Subtype.val (ea.apply_symm_apply ⟨z, hzs⟩)
  have htz_neg : tz < 0 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with h0 | hpos_tz
    · have hza : z = a := by rw [← htz_eq, ← h0, hea0]
      have hnotu : z ∈ (unstableSet F a)ᶜ := hsp.2.2.2.2.2.1 ▸ Or.inl hzneg
      exact hnotu (hza ▸ mem_unstableSet_self F a)
    · have haz : LeafLt F hpos a z := by simpa only [htz_eq, hea0] using hea_lt hpos_tz
      exact Set.disjoint_left.mp hsp.2.2.2.2.1 hzneg haz.1
  simpa only [htz_eq, hea0] using hea_lt htz_neg

/-- On a single stable leaf `W^s(F, a)`, membership in `H_+(a)` forces `LeafLt a z`. -/
private lemma leafLt_of_mem_stableSet_and_unstableHalfPos
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    {a z : E} (hzs : z ∈ stableSet F a) (hzpos : z ∈ unstableHalfPos F hpos a) :
    LeafLt F hpos a z := by
  have hsp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
  obtain ⟨ea, hea0, hea_lt⟩ :=
    exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc a
  let tz := ea.symm ⟨z, hzs⟩
  have htz_eq : (ea tz : E) = z := congrArg Subtype.val (ea.apply_symm_apply ⟨z, hzs⟩)
  have htz_pos : 0 < tz := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hneg
    · have hza : z = a := by rw [← htz_eq, h0, hea0]
      have hnotu : z ∈ (unstableSet F a)ᶜ := hsp.2.2.2.2.2.1 ▸ Or.inr hzpos
      exact hnotu (hza ▸ mem_unstableSet_self F a)
    · have hza : LeafLt F hpos z a := by simpa only [htz_eq, hea0] using hea_lt hneg
      exact Set.disjoint_left.mp hsp.2.2.2.2.1 hza.2 hzpos
  simpa only [htz_eq, hea0] using hea_lt htz_pos

/-- Any point `q` strictly between `ep a` and `ep b` in `LeafLt` has its unstable leaf meeting the
open stable segment `ep '' (a, b)` in a unique parameter `t ∈ (a, b)`. -/
private lemma existsUnique_stableParam_mem_unstableSet
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    {p : E} (ep : ℝ ≃ₜ ↥(stableSet F p))
    (hep_lt : ∀ {t₁ t₂ : ℝ}, t₁ < t₂ → LeafLt F hpos (ep t₁ : E) (ep t₂ : E))
    {a b : ℝ} (hab : a < b) {q : E}
    (haq : LeafLt F hpos (ep a : E) q) (hqb : LeafLt F hpos q (ep b : E)) :
    ∃! t : ℝ, t ∈ Set.Ioo a b ∧ (ep t : E) ∈ unstableSet F q := by
  have hsp := unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc q
  let γ : ℝ → E := fun t ↦ (ep t : E)
  have hγ_cont : Continuous γ := continuous_subtype_val.comp ep.continuous
  have hconn : IsConnected (γ '' Set.Icc a b) :=
    (isConnected_Icc hab.le).image γ hγ_cont.continuousOn
  have hex : ∃ t ∈ Set.Icc a b, γ t ∈ unstableSet F q := by
    by_contra hno; push Not at hno
    have hsub : γ '' Set.Icc a b ⊆ unstableHalfNeg F hpos q ∪ unstableHalfPos F hpos q := by
      rintro _ ⟨t, ht, rfl⟩
      rw [hsp.2.2.2.2.2.1]
      exact hno t ht
    have hne1 : (γ '' Set.Icc a b ∩ unstableHalfNeg F hpos q).Nonempty :=
      ⟨γ a, ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, haq.2⟩
    have hne2 : (γ '' Set.Icc a b ∩ unstableHalfPos F hpos q).Nonempty :=
      ⟨γ b, ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, hqb.1⟩
    obtain ⟨w, -, hw1, hw2⟩ := hconn.2 _ _ hsp.1 hsp.2.1 hsub hne1 hne2
    exact Set.disjoint_left.mp hsp.2.2.2.2.1 hw1 hw2
  obtain ⟨t, htIcc, htu⟩ := hex
  have hta : a < t := lt_of_le_of_ne htIcc.1 fun h0 ↦ by
    have hqq : LeafLt F hpos q q :=
      leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (h0.symm ▸ mem_unstableSet_comm.mp htu) (mem_unstableSet_self F q) haq
    exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hqq hqq
  have htb : t < b := lt_of_le_of_ne htIcc.2 fun h1 ↦ by
    have hqq : LeafLt F hpos q q :=
      leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F q) (h1 ▸ mem_unstableSet_comm.mp htu) hqb
    exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hqq hqq
  refine ⟨t, ⟨⟨hta, htb⟩, htu⟩, fun s ⟨_, hsu⟩ ↦ ?_⟩
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have hqq : LeafLt F hpos q q :=
      leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_comm.mp hsu) (mem_unstableSet_comm.mp htu) (hep_lt hlt)
    exact (leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hqq hqq).elim
  · exact heq
  · have hqq : LeafLt F hpos q q :=
      leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_comm.mp htu) (mem_unstableSet_comm.mp hsu) (hep_lt hgt)
    exact (leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hqq hqq).elim

/-- **Sacksteder–Imanishi Holonomy Obstruction**: assuming every unstable leaf has dense `Γ`-orbit,
there cannot exist `p, q ∈ W^u(p), z ∈ W^s(p)` with `LeafLt p z` and `W^u(z) ∩ W^s(q) = ∅`. -/
private lemma not_exists_pos_triple_disjoint
    [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    {P : E → M} (hP : IsCoveringMap P) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hdeck_sep : ∀ g : deck P, g ≠ 1 → ∀ a : E, r₁ ≤ dist a (g • a))
    {f : M ≃ₜ M} (hsem : ∀ x : E, P (F x) = f (P x))
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (k : ℤ)) a) ((F ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet F ε a →
      ∀ k : ℕ, dist ((F ^ (-(k : ℤ))) a) ((F ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin u) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 u F ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 u F ε (hpos a))
      (hb : IsLocalProductChart 1 u F ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin u)) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y)))
    (Γ : Subgroup (deck P))
    (hΓ_mem : ∀ g : deck P,
      g ∈ Γ ↔ ∀ a b : E, LeafLt F hpos a b ↔ LeafLt F hpos (g • a) (g • b))
    (hΓ_idx : ∀ g₁ g₂ : deck P, g₁ ∉ Γ → g₂ ∉ Γ → g₁⁻¹ * g₂ ∈ Γ)
    (hdense : ∀ z₀ : E, Dense (⋃ g ∈ Γ, (fun x : E ↦ g • x) '' unstableSet F z₀))
    {p q z : E} (hq_u : q ∈ unstableSet F p) (hz_s : z ∈ stableSet F p)
    (hpz : LeafLt F hpos p z) (hdisj : ¬ (unstableSet F z ∩ stableSet F q).Nonempty) :
    False := by
  -- Step 1: Connect `p` to `q` inside `W^u(p)` and isolate the first point `qstar = α sstar`
  -- where `W^s(qstar)` misses `W^u(z)`.
  obtain ⟨eu⟩ :=
    exists_unstableSet_homeomorph_euclideanSpace hlam hε hr₀ hcon_s hcon_u hpos hh hinc p
  let u₀ : EuclideanSpace ℝ (Fin u) := eu ⟨p, mem_unstableSet_self F p⟩
  let u₁ : EuclideanSpace ℝ (Fin u) := eu ⟨q, hq_u⟩
  let α : ℝ → E := fun s ↦ (eu.symm ((1 - s) • u₀ + s • u₁) : E)
  have hα_cont : Continuous α :=
    continuous_subtype_val.comp (eu.symm.continuous.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)))
  have hα_u : ∀ s : ℝ, α s ∈ unstableSet F p := fun s ↦ (eu.symm _).2
  have hα0 : α 0 = p := by
    dsimp only [α, u₀]
    rw [sub_zero, one_smul, zero_smul, add_zero, eu.symm_apply_apply]
  have hα1 : α 1 = q := by
    dsimp only [α, u₁]
    rw [sub_self, zero_smul, one_smul, zero_add, eu.symm_apply_apply]
  let G : Set E := {x : E | (unstableSet F z ∩ stableSet F x).Nonempty}
  have hG_open : IsOpen G :=
    isOpen_stableSaturation_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc z
  let Bad : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ (α ⁻¹' Gᶜ)
  have hBad_cl : IsClosed Bad :=
    isClosed_Icc.inter (hG_open.isClosed_compl.preimage hα_cont)
  have h1Bad : (1 : ℝ) ∈ Bad := ⟨⟨zero_le_one, le_rfl⟩, by simpa only [Set.mem_preimage,
    Set.mem_compl_iff, G, Set.mem_ofPred_eq, hα1] using hdisj⟩
  have hBad_ne : Bad.Nonempty := ⟨1, h1Bad⟩
  have hBad_bdd : BddBelow Bad := ⟨0, fun _ ht ↦ ht.1.1⟩
  let sstar : ℝ := sInf Bad
  have hsstar_Bad : sstar ∈ Bad :=
    hBad_cl.closure_eq ▸ csInf_mem_closure hBad_ne hBad_bdd
  have hsstar_pos : 0 < sstar := lt_of_le_of_ne hsstar_Bad.1.1 fun h0 ↦ by
    have h0G : α 0 ∈ G := ⟨z, mem_unstableSet_self F z, hα0.symm ▸ hz_s⟩
    exact hsstar_Bad.2 (h0 ▸ h0G)
  let qstar : E := α sstar
  have hqstar_u : qstar ∈ unstableSet F p := hα_u sstar
  have hqstar_disj : ¬ (unstableSet F z ∩ stableSet F qstar).Nonempty := hsstar_Bad.2
  have hgood : ∀ {s : ℝ}, s ∈ Set.Ico 0 sstar → (unstableSet F z ∩ stableSet F (α s)).Nonempty :=
    fun {s} hs ↦ by
      by_contra hno
      have hsBad : s ∈ Bad := ⟨⟨hs.1, hs.2.le.trans hsstar_Bad.1.2⟩, hno⟩
      exact not_lt_of_ge (csInf_le hBad_bdd hsBad) hs.2
  -- Step 2: Parametrize `W^s(p)` and `W^s(qstar)` and define the strictly increasing holonomy
  -- height `τ : (0, ∞) → (0, T₀)` with supremum `That ∈ (0, T₀]`.
  obtain ⟨ep, hep0, hep_lt⟩ :=
    exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc p
  obtain ⟨eqs, heqs0, heqs_lt⟩ :=
    exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc qstar
  have hep_lt_iff : ∀ {t₁ t₂ : ℝ}, LeafLt F hpos (ep t₁ : E) (ep t₂ : E) ↔ t₁ < t₂ :=
    fun {t₁ t₂} ↦ by
      constructor
      · intro hlp
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · subst heq
          exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlp hlp
        · exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hlp (hep_lt hgt)
      · exact hep_lt
  let T₀ : ℝ := ep.symm ⟨z, hz_s⟩
  have hepT₀ : (ep T₀ : E) = z := congrArg Subtype.val (ep.apply_symm_apply ⟨z, hz_s⟩)
  have hT₀_pos : 0 < T₀ := hep_lt_iff.mp (by rwa [hep0, hepT₀])
  -- Every point `eqs u` (`u > 0`) lies strictly below `z` in `LeafLt`.
  have heqs_lt_z : ∀ {u_val : ℝ}, 0 < u_val → LeafLt F hpos (eqs u_val : E) z := by
    intro u_val hu_pos
    have hq_lt_u : LeafLt F hpos qstar (eqs u_val : E) := by
      simpa only [heqs0] using heqs_lt hu_pos
    obtain ⟨δ, hδ_pos, Φ, -, hΦ00, hΦ01, hΦy0, hΦ_u, hΦ_s, hΦ_lt, hΦ_surj⟩ :=
      exists_stableSegment_tube hlam hε hr₀ hcon_s hcon_u hpos hh hinc (eqs u_val).2 hq_lt_u
    let U : Set E := hpos qstar '' (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin u)) δ)
    have hU_open : IsOpen U :=
      (hh qstar).1.1.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
    have hnhds : α ⁻¹' U ∈ nhds sstar :=
      hα_cont.continuousAt.preimage_mem_nhds
        (hU_open.mem_nhds ⟨(0, 0), ⟨Set.mem_univ _, Metric.mem_ball_self hδ_pos⟩,
          (hh qstar).2.1⟩)
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.mp hnhds
    let s : ℝ := max 0 (sstar - η / 2)
    have hs_lt : s < sstar := max_lt hsstar_pos (by linarith)
    have hs_Ico : s ∈ Set.Ico 0 sstar := ⟨le_max_left _ _, hs_lt⟩
    have hαs_U : α s ∈ U := by
      have hdist : dist s sstar < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have hle : sstar - η / 2 ≤ s := le_max_right _ _
        linarith
      exact hη (Metric.mem_ball.mpr hdist)
    obtain ⟨⟨sy, vy⟩, ⟨-, hvy_ball⟩, hvy_eq⟩ := hαs_U
    have hαs_u : α s ∈ unstableSet F qstar :=
      mem_unstableSet_trans (mem_unstableSet_comm.mp hqstar_u) (hα_u s)
    have hαs_loc : α s ∈ localUnstableSet F ε qstar := by
      have hpl := unstableSet_inter_range_chart_eq_plaque hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F qstar) ⟨(0, 0), (hh qstar).2.1⟩
      have hmem : α s ∈ unstableSet F qstar ∩ Set.range (hpos qstar) :=
        ⟨hαs_u, ⟨(sy, vy), hvy_eq⟩⟩
      rw [hpl] at hmem
      exact hmem.1
    have hsy0 : sy = 0 := by
      have hcs : chartCoordS (hpos qstar) (hh qstar).1.1 (α s) =
          chartCoordS (hpos qstar) (hh qstar).1.1 qstar :=
        ((mem_localUnstableSet_iff_chartCoordS_eq (hh qstar).1 ⟨(0, 0), (hh qstar).2.1⟩
          ⟨(sy, vy), hvy_eq⟩).mp hαs_loc).symm
      have hq_cs : chartCoordS (hpos qstar) (hh qstar).1.1 qstar = 0 := by
        calc chartCoordS (hpos qstar) (hh qstar).1.1 qstar
            = chartCoordS (hpos qstar) (hh qstar).1.1 (hpos qstar (0, 0)) :=
              congrArg _ (hh qstar).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      rw [← hvy_eq, chartCoordS_apply, hq_cs] at hcs
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hcs
    have hΦvy0 : Φ vy 0 = α s := by rw [hΦy0 vy hvy_ball, ← hsy0, hvy_eq]
    obtain ⟨w, hw_u, hw_s⟩ := hgood hs_Ico
    have hw_gt : LeafLt F hpos (α s) w :=
      leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc (hα_u s) hw_u hpz
    obtain ⟨es, hes0, hes_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc (α s)
    have hΦvy1_s : Φ vy 1 ∈ stableSet F (α s) := by
      rw [← hΦvy0]; exact hΦ_s vy hvy_ball 1 ⟨zero_le_one, le_rfl⟩
    let tw := es.symm ⟨w, hw_s⟩
    let t1 := es.symm ⟨Φ vy 1, hΦvy1_s⟩
    have hetw : (es tw : E) = w := congrArg Subtype.val (es.apply_symm_apply ⟨w, hw_s⟩)
    have het1 : (es t1 : E) = Φ vy 1 :=
      congrArg Subtype.val (es.apply_symm_apply ⟨Φ vy 1, hΦvy1_s⟩)
    have h1_lt_w : LeafLt F hpos (Φ vy 1) w := by
      rcases lt_trichotomy t1 tw with hlt | heq | hgt
      · simpa only [het1, hetw] using hes_lt hlt
      · have hweq : Φ vy 1 = w := by rw [← het1, ← hetw, heq]
        have h01u : Φ 0 1 ∈ unstableSet F z :=
          mem_unstableSet_trans hw_u (mem_unstableSet_comm.mp
            (hweq ▸ hΦ_u vy hvy_ball 1 ⟨zero_le_one, le_rfl⟩))
        have h01s : Φ 0 1 ∈ stableSet F qstar := by rw [hΦ01]; exact (eqs u_val).2
        exact (hqstar_disj ⟨Φ 0 1, h01u, h01s⟩).elim
      · have hw_lt_1 : LeafLt F hpos w (Φ vy 1) := by simpa only [het1, hetw] using hes_lt hgt
        obtain ⟨t, htIcc, hΦvt⟩ := hΦ_surj vy hvy_ball w (hΦvy0.symm ▸ hw_s)
          (Or.inr (hΦvy0.symm ▸ hw_gt)) (Or.inr hw_lt_1)
        have h0tu : Φ 0 t ∈ unstableSet F z :=
          mem_unstableSet_trans hw_u (mem_unstableSet_comm.mp
            (hΦvt ▸ hΦ_u vy hvy_ball t htIcc))
        have h0ts : Φ 0 t ∈ stableSet F qstar := by
          rw [← hΦ00]; exact hΦ_s 0 (Metric.mem_ball_self hδ_pos) t htIcc
        exact (hqstar_disj ⟨Φ 0 t, h0tu, h0ts⟩).elim
    have hΦ1_u : (eqs u_val : E) ∈ unstableSet F (Φ vy 1) :=
      mem_unstableSet_comm.mp (hΦ01 ▸ hΦ_u vy hvy_ball 1 ⟨zero_le_one, le_rfl⟩)
    exact leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      hΦ1_u (mem_unstableSet_comm.mp hw_u) h1_lt_w
  -- Define `τ : ℝ → ℝ` on `u > 0` via `existsUnique_stableParam_mem_unstableSet`.
  have hτ_ex : ∀ u_val : ℝ, ∃ t : ℝ,
      0 < u_val → t ∈ Set.Ioo 0 T₀ ∧ (ep t : E) ∈ unstableSet F (eqs u_val : E) := fun u_val ↦ by
    by_cases hu : 0 < u_val
    · have hp_lt : LeafLt F hpos (ep 0 : E) (eqs u_val : E) := by
        rw [hep0]
        exact leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_comm.mp hqstar_u) (mem_unstableSet_self F _)
          (by simpa only [heqs0] using heqs_lt hu)
      have hu_lt : LeafLt F hpos (eqs u_val : E) (ep T₀ : E) := by
        rw [hepT₀]; exact heqs_lt_z hu
      obtain ⟨t, ht, -⟩ := existsUnique_stableParam_mem_unstableSet hlam hε hr₀ hcon_s hcon_u
        hpos hh hinc ep hep_lt hT₀_pos hp_lt hu_lt
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun h ↦ (hu h).elim⟩
  choose τ hτ using hτ_ex
  have hτ_mono : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ < u₂ → τ u₁ < τ u₂ := fun {u₁ u₂} hu₁ hlt ↦ by
    have h1 := (hτ u₁ hu₁).2
    have h2 := (hτ u₂ (hu₁.trans hlt)).2
    have hlt_ep : LeafLt F hpos (ep (τ u₁) : E) (ep (τ u₂) : E) :=
      leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc h1 h2 (heqs_lt hlt)
    exact hep_lt_iff.mp hlt_ep
  let That : ℝ := sSup (τ '' Set.Ioi (0 : ℝ))
  have hImg_ne : (τ '' Set.Ioi (0 : ℝ)).Nonempty := ⟨τ 1, 1, zero_lt_one, rfl⟩
  have hImg_bdd : BddAbove (τ '' Set.Ioi (0 : ℝ)) := by
    refine ⟨T₀, ?_⟩
    rintro _ ⟨u_val, hu, rfl⟩
    exact (hτ u_val hu).1.2.le
  have hτ_lt_That : ∀ {u_val : ℝ}, 0 < u_val → τ u_val < That := fun {u_val} hu ↦
    lt_of_lt_of_le (hτ_mono hu (lt_add_one u_val))
      (le_csSup hImg_bdd ⟨u_val + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩)
  let zhat : E := (ep That : E)
  have hτ_tend : Tendsto (fun m : ℕ ↦ τ ((m : ℝ) + 1)) atTop (nhds That) := by
    rw [Metric.tendsto_atTop]
    intro δ' hδ'
    have hlt_sSup : That - δ' < sSup (τ '' Set.Ioi (0 : ℝ)) := by linarith
    obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hu₀_gt⟩ := exists_lt_of_lt_csSup hImg_ne hlt_sSup
    obtain ⟨N, hN⟩ := exists_nat_gt u₀
    refine ⟨N, fun m hm ↦ ?_⟩
    have hm_gt : u₀ < (m : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ m + 1))
    have h1 : τ u₀ < τ ((m : ℝ) + 1) := hτ_mono hu₀ hm_gt
    have h2 : τ ((m : ℝ) + 1) < That := hτ_lt_That (by positivity)
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h2)]
    linarith
  -- Step 3: Shift `eqs (m + 1)` into a compact fundamental domain `K` and take a convergent
  -- subsequence `x_{φ j} → x_inf ∈ K`.
  obtain ⟨K, hK_comp, hK_cov⟩ :=
    exists_compact_fundamental_domain hP hr₁ hP_lift hP_loc_iso Γ hΓ_idx
  choose gseq hgseq_Γ hgseq_K using fun m : ℕ ↦ hK_cov (eqs ((m : ℝ) + 1) : E)
  let xseq : ℕ → E := fun m ↦ gseq m • (eqs ((m : ℝ) + 1) : E)
  obtain ⟨x_inf, -, φ, hφ_mono, hx_tend⟩ := hK_comp.isSeqCompact hgseq_K
  have hτφ_tend : Tendsto (fun j : ℕ ↦ (ep (τ ((φ j : ℝ) + 1)) : E)) atTop (nhds zhat) :=
    ((continuous_subtype_val.comp ep.continuous).continuousAt.tendsto).comp
      (hτ_tend.comp hφ_mono.tendsto_atTop)
  -- Step 4: Show the open positive stable ray of `x_inf` is disjoint from the `Γ`-orbit of
  -- `W^u(zhat)` via a 1D IVT argument on `[a, That]`.
  have hpos_ray_disj : ∀ w ∈ stableSet F x_inf, LeafLt F hpos x_inf w →
      w ∉ ⋃ g ∈ Γ, (fun x : E ↦ g • x) '' unstableSet F zhat := by
    intro vstar hvstar_s hvstar_gt hmem
    simp only [Set.mem_iUnion, Set.mem_image] at hmem
    obtain ⟨gstar, hgstarΓ, w_z, hw_z_u, hvstar_eq⟩ := hmem
    have hgstar_zhat_u : gstar • zhat ∈ unstableSet F vstar := by
      obtain ⟨-, hgu⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem gstar
      rw [← hvstar_eq]
      exact (hgu w_z zhat).mp (mem_unstableSet_comm.mp hw_z_u)
    obtain ⟨ex, hex0, hex_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc x_inf
    let sv : ℝ := ex.symm ⟨vstar, hvstar_s⟩
    have hsv_eq : (ex sv : E) = vstar :=
      congrArg Subtype.val (ex.apply_symm_apply ⟨vstar, hvstar_s⟩)
    have hsv_pos : 0 < sv := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hneg
      · have hveq : vstar = x_inf := by rw [← hsv_eq, h0, hex0]
        exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hvstar_gt
          (hveq ▸ hvstar_gt)
      · have hrev : LeafLt F hpos vstar x_inf := by
          simpa only [hsv_eq, hex0] using hex_lt hneg
        exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hvstar_gt hrev
    let m_pt : E := (ex (sv / 2) : E)
    let r_pt : E := (ex (sv + 1) : E)
    have hx_lt_m : LeafLt F hpos x_inf m_pt := by
      simpa only [hex0] using hex_lt (by linarith : (0 : ℝ) < sv / 2)
    have hm_lt_v : LeafLt F hpos m_pt vstar := by
      simpa only [hsv_eq] using hex_lt (by linarith : sv / 2 < sv)
    have hv_lt_r : LeafLt F hpos vstar r_pt := by
      simpa only [hsv_eq] using hex_lt (by linarith : sv < sv + 1)
    have hx_lt_r : LeafLt F hpos x_inf r_pt := by
      simpa only [hex0] using hex_lt (by linarith : (0 : ℝ) < sv + 1)
    have hm_lt_r : LeafLt F hpos m_pt r_pt :=
      leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc hm_lt_v hv_lt_r
    -- Stable tube along `[x_inf, r_pt]`.
    obtain ⟨δ, hδ_pos, Φ, -, hΦ00, hΦ01, hΦy0, hΦ_u, hΦ_s, hΦ_lt, hΦ_surj⟩ :=
      exists_stableSegment_tube hlam hε hr₀ hcon_s hcon_u hpos hh hinc (ex (sv + 1)).2 hx_lt_r
    obtain ⟨tm, htmIcc, hΦtm⟩ := hΦ_surj 0 (Metric.mem_ball_self hδ_pos) m_pt
      (hΦ00.symm ▸ (ex (sv / 2)).2) (Or.inr (hΦ00.symm ▸ hx_lt_m))
      (Or.inr (hΦ01.symm ▸ hm_lt_r))
    have htm_lt1 : tm < 1 := lt_of_le_of_ne htmIcc.2 fun h1 ↦ by
      have hmr : m_pt = r_pt := by rw [← hΦtm, h1, hΦ01]
      exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc hm_lt_r (hmr ▸ hm_lt_r)
    let U_tube : Set E :=
      hpos x_inf '' (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin u)) δ)
    have hU_tube_open : IsOpen U_tube :=
      (hh x_inf).1.1.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
    have hev1 : ∀ᶠ j : ℕ in atTop, xseq (φ j) ∈ U_tube :=
      hx_tend.eventually (hU_tube_open.mem_nhds
        ⟨(0, 0), ⟨Set.mem_univ _, Metric.mem_ball_self hδ_pos⟩, (hh x_inf).2.1⟩)
    have hev2 : ∀ᶠ j : ℕ in atTop, xseq (φ j) ∈ unstableHalfNeg F hpos m_pt :=
      hx_tend.eventually
        ((unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc m_pt).1.mem_nhds
          hx_lt_m.2)
    let W_m : Set E :=
      {y : E | ∃ q' ∈ stableSet F m_pt, LeafLt F hpos m_pt q' ∧ y ∈ unstableSet F q'}
    have hW_m_open : IsOpen W_m :=
      isOpen_unstableSaturation_posRay hlam hε hr₀ hcon_s hcon_u hpos hh hinc m_pt
    have hgstar_zhat_Wm : gstar • zhat ∈ W_m :=
      ⟨vstar, mem_stableSet_trans (mem_stableSet_comm.mp (ex (sv / 2)).2) hvstar_s,
        hm_lt_v, hgstar_zhat_u⟩
    have hgstar_tend :
        Tendsto (fun j : ℕ ↦ gstar • (ep (τ ((φ j : ℝ) + 1)) : E)) atTop
          (nhds (gstar • zhat)) :=
      (gstar.1.continuous.continuousAt.tendsto).comp hτφ_tend
    have hev3 : ∀ᶠ j : ℕ in atTop, gstar • (ep (τ ((φ j : ℝ) + 1)) : E) ∈ W_m :=
      hgstar_tend.eventually (hW_m_open.mem_nhds hgstar_zhat_Wm)
    obtain ⟨j, ⟨hj_tube, hj_neg⟩, hj_Wm⟩ := ((hev1.and hev2).and hev3).exists
    obtain ⟨⟨sj, uj⟩, ⟨-, huj_ball⟩, huj_eq⟩ := hj_tube
    have hΦuj0 : Φ uj 0 = hpos x_inf (0, uj) := hΦy0 uj huj_ball
    have hxj_s_Φ0 : xseq (φ j) ∈ stableSet F (Φ uj 0) := by
      have hloc : xseq (φ j) ∈ localStableSet F ε (Φ uj 0) := by
        rw [mem_localStableSet_iff_chartCoordU_eq (hh x_inf).1 ⟨(0, uj), hΦuj0.symm⟩
          ⟨(sj, uj), huj_eq⟩, hΦuj0, ← huj_eq, chartCoordU_apply, chartCoordU_apply]
      exact localStableSet_subset_stableSet_of_exp hlam hcon_s _ hloc
    have hΦtm_s_xj : Φ uj tm ∈ stableSet F (xseq (φ j)) :=
      mem_stableSet_trans (mem_stableSet_comm.mp hxj_s_Φ0) (hΦ_s uj huj_ball tm htmIcc)
    have hΦtm_u_m : Φ uj tm ∈ unstableSet F m_pt := hΦtm ▸ hΦ_u uj huj_ball tm htmIcc
    have hxj_neg_Φtm : xseq (φ j) ∈ unstableHalfNeg F hpos (Φ uj tm) := by
      have hheq := unstableHalfSpaces_eq_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u
        hpos hh hinc hΦtm_u_m
      rwa [hheq.1]
    have hxj_lt_Φtm : LeafLt F hpos (xseq (φ j)) (Φ uj tm) :=
      leafLt_of_mem_stableSet_and_unstableHalfNeg hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_stableSet_comm.mp hΦtm_s_xj) hxj_neg_Φtm
    have hxj_lt_m : LeafLt F hpos (xseq (φ j)) m_pt :=
      leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        (mem_unstableSet_self F _) (mem_unstableSet_comm.mp hΦtm_u_m) hxj_lt_Φtm
    have hΦtm_lt_1 : LeafLt F hpos (Φ uj tm) (Φ uj 1) :=
      hΦ_lt uj huj_ball tm htmIcc 1 ⟨zero_le_one, le_rfl⟩ htm_lt1
    have hxj_lt_Φ1 : LeafLt F hpos (xseq (φ j)) (Φ uj 1) :=
      leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc hxj_lt_Φtm hΦtm_lt_1
    -- Define `a < b` and `h ∈ Γ` with `ep a < h • ep a` and `h • ep b < ep b`.
    let a : ℝ := τ ((φ j : ℝ) + 1)
    let b : ℝ := That
    have hab : a < b := hτ_lt_That (by positivity)
    let gj : deck P := gseq (φ j)
    have hgjΓ : gj ∈ Γ := hgseq_Γ (φ j)
    let h : deck P := gj⁻¹ * gstar
    have hhΓ : h ∈ Γ := Γ.mul_mem (Γ.inv_mem hgjΓ) hgstarΓ
    -- Inequality 1: `LeafLt (ep a) (h • ep a)`.
    have h_lt_a : LeafLt F hpos (ep a : E) (h • (ep a : E)) := by
      obtain ⟨qm, -, hmqm, hga_u⟩ := hj_Wm
      have hm_lt_ga : LeafLt F hpos m_pt (gstar • (ep a : E)) :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_self F m_pt) hga_u hmqm
      have hxj_lt_ga : LeafLt F hpos (xseq (φ j)) (gstar • (ep a : E)) :=
        leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc hxj_lt_m hm_lt_ga
      obtain ⟨-, hgu_gj⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem gj
      have hgj_epa_u : gj • (ep a : E) ∈ unstableSet F (xseq (φ j)) :=
        (hgu_gj _ _).mp (hτ ((φ j : ℝ) + 1) (by positivity)).2
      have hgj_lt : LeafLt F hpos (gj • (ep a : E)) (gstar • (ep a : E)) :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          hgj_epa_u (mem_unstableSet_self F _) hxj_lt_ga
      have hsh := ((hΓ_mem gj⁻¹).mp (Γ.inv_mem hgjΓ) _ _).mp hgj_lt
      simpa only [h, inv_smul_smul, mul_smul] using hsh
    -- Inequality 2: `LeafLt (h • ep b) (ep b)`.
    have h_lt_b : LeafLt F hpos (h • (ep b : E)) (ep b : E) := by
      obtain ⟨hgs_gj, -⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem gj
      have hΦ1_s_xj : Φ uj 1 ∈ stableSet F (xseq (φ j)) :=
        mem_stableSet_trans (mem_stableSet_comm.mp hxj_s_Φ0)
          (hΦ_s uj huj_ball 1 ⟨zero_le_one, le_rfl⟩)
      let w₁ : E := gj⁻¹ • (Φ uj 1)
      have hw₁_s : w₁ ∈ stableSet F qstar := by
        have h1 : w₁ ∈ stableSet F (eqs ((φ j : ℝ) + 1) : E) :=
          (hgs_gj _ _).mpr (by simpa only [w₁, smul_inv_smul] using hΦ1_s_xj)
        exact mem_stableSet_trans (eqs ((φ j : ℝ) + 1)).2 h1
      have hw₁_gt : LeafLt F hpos (eqs ((φ j : ℝ) + 1) : E) w₁ := by
        have hsh := ((hΓ_mem gj⁻¹).mp (Γ.inv_mem hgjΓ) _ _).mp hxj_lt_Φ1
        simpa only [xseq, gj, inv_smul_smul, w₁] using hsh
      let B : ℝ := eqs.symm ⟨w₁, hw₁_s⟩
      have hB_eq : (eqs B : E) = w₁ :=
        congrArg Subtype.val (eqs.apply_symm_apply ⟨w₁, hw₁_s⟩)
      have hB_pos : 0 < B := by
        have h0_lt : LeafLt F hpos qstar w₁ :=
          leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc
            (by simpa only [heqs0] using heqs_lt (by positivity : (0 : ℝ) < (φ j : ℝ) + 1))
            hw₁_gt
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h0 | hneg
        · have hweq : w₁ = qstar := by rw [← hB_eq, h0, heqs0]
          exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc h0_lt (hweq ▸ h0_lt)
        · have hrev : LeafLt F hpos w₁ qstar := by
            simpa only [hB_eq, heqs0] using heqs_lt hneg
          exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc h0_lt hrev
      have hΦ1_u_r : Φ uj 1 ∈ unstableSet F r_pt := by
        dsimp only [r_pt]
        rw [← hΦ01]
        exact hΦ_u uj huj_ball 1 ⟨zero_le_one, le_rfl⟩
      have hgz_lt_Φ1 : LeafLt F hpos (gstar • (ep b : E)) (Φ uj 1) :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          hgstar_zhat_u hΦ1_u_r hv_lt_r
      have hhb_lt_w₁ : LeafLt F hpos (h • (ep b : E)) w₁ := by
        have hsh := ((hΓ_mem gj⁻¹).mp (Γ.inv_mem hgjΓ) _ _).mp hgz_lt_Φ1
        simpa only [h, mul_smul, w₁] using hsh
      have hhb_lt_epB : LeafLt F hpos (h • (ep b : E)) (ep (τ B) : E) :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_self F _) (hB_eq ▸ (hτ B hB_pos).2) hhb_lt_w₁
      exact leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc hhb_lt_epB
        (hep_lt (hτ_lt_That hB_pos))
    -- 1D IVT on `[a, b]` for the holonomy transfer map `ψ : [a, b] → (a, b)`.
    have hψ_ex : ∀ t : ℝ, ∃ s : ℝ,
        t ∈ Set.Icc a b → s ∈ Set.Ioo a b ∧ (ep s : E) ∈ unstableSet F (h • (ep t : E)) :=
      fun t ↦ by
        by_cases ht : t ∈ Set.Icc a b
        · have h1 : LeafLt F hpos (ep a : E) (h • (ep t : E)) := by
            rcases eq_or_lt_of_le ht.1 with rfl | hgt
            · exact h_lt_a
            · exact leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc h_lt_a
                (((hΓ_mem h).mp hhΓ _ _).mp (hep_lt hgt))
          have h2 : LeafLt F hpos (h • (ep t : E)) (ep b : E) := by
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact h_lt_b
            · exact leafLt_trans hlam hε hr₀ hcon_s hcon_u hpos hh hinc
                (((hΓ_mem h).mp hhΓ _ _).mp (hep_lt hlt)) h_lt_b
          obtain ⟨s, hs, -⟩ := existsUnique_stableParam_mem_unstableSet hlam hε hr₀ hcon_s
            hcon_u hpos hh hinc ep hep_lt hab h1 h2
          exact ⟨s, fun _ ↦ hs⟩
        · exact ⟨a, fun hmem ↦ (ht hmem).elim⟩
    choose ψ hψ using hψ_ex
    have hψ_cont : ContinuousOn ψ (Set.Icc a b) := by
      rw [Metric.continuousOn_iff]
      intro t₀ ht₀ ε' hε'
      let s₀ : ℝ := ψ t₀
      have hs₀_u : (ep s₀ : E) ∈ unstableSet F (h • (ep t₀ : E)) := (hψ t₀ ht₀).2
      have hlt_lo : LeafLt F hpos (ep (s₀ - ε') : E) (h • (ep t₀ : E)) :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_self F _) (mem_unstableSet_comm.mp hs₀_u)
          (hep_lt (by linarith))
      have hlt_hi : LeafLt F hpos (h • (ep t₀ : E)) (ep (s₀ + ε') : E) :=
        leafLt_of_mem_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_unstableSet_comm.mp hs₀_u) (mem_unstableSet_self F _)
          (hep_lt (by linarith))
      let V : Set E :=
        unstableHalfPos F hpos (ep (s₀ - ε') : E) ∩
          unstableHalfNeg F hpos (ep (s₀ + ε') : E)
      have hV_open : IsOpen V :=
        (unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc _).2.1.inter
          (unstableHalfSpaces_spec hlam hε hr₀ hcon_s hcon_u hpos hh hinc _).1
      have hcont_h : Continuous (fun t : ℝ ↦ h • (ep t : E)) :=
        h.1.continuous.comp (continuous_subtype_val.comp ep.continuous)
      have hnhds_t₀ : (fun t : ℝ ↦ h • (ep t : E)) ⁻¹' V ∈ nhds t₀ :=
        hcont_h.continuousAt.preimage_mem_nhds (hV_open.mem_nhds ⟨hlt_lo.1, hlt_hi.2⟩)
      obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhds_iff.mp hnhds_t₀
      refine ⟨δ', hδ'_pos, fun t ht hdist ↦ ?_⟩
      have htV : h • (ep t : E) ∈ V := hδ' (Metric.mem_ball.mpr hdist)
      have hψt_u : (ep (ψ t) : E) ∈ unstableSet F (h • (ep t : E)) := (hψ t ht).2
      have hψt_pos : (ep (ψ t) : E) ∈ unstableHalfPos F hpos (ep (s₀ - ε') : E) :=
        (unstableHalfSpaces_saturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc hψt_u).2 htV.1
      have hψt_neg : (ep (ψ t) : E) ∈ unstableHalfNeg F hpos (ep (s₀ + ε') : E) :=
        (unstableHalfSpaces_saturated hlam hε hr₀ hcon_s hcon_u hpos hh hinc hψt_u).1 htV.2
      have h1 : s₀ - ε' < ψ t := hep_lt_iff.mp
        (leafLt_of_mem_stableSet_and_unstableHalfPos hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_stableSet_trans (mem_stableSet_comm.mp (ep (s₀ - ε')).2) (ep (ψ t)).2)
          hψt_pos)
      have h2 : ψ t < s₀ + ε' := hep_lt_iff.mp
        (leafLt_of_mem_stableSet_and_unstableHalfNeg hlam hε hr₀ hcon_s hcon_u hpos hh hinc
          (mem_stableSet_trans (mem_stableSet_comm.mp (ep (s₀ + ε')).2) (ep (ψ t)).2)
          hψt_neg)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hdiff_cont : ContinuousOn (fun t : ℝ ↦ ψ t - t) (Set.Icc a b) :=
      hψ_cont.sub continuousOn_id
    have h0_mem : (0 : ℝ) ∈ Set.Icc (ψ b - b) (ψ a - a) :=
      ⟨sub_nonpos.mpr (hψ b ⟨hab.le, le_rfl⟩).1.2.le,
        sub_nonneg.mpr (hψ a ⟨le_rfl, hab.le⟩).1.1.le⟩
    obtain ⟨tstar, htstar, hfix⟩ := intermediate_value_Icc' hab.le hdiff_cont h0_mem
    have hψ_eq : ψ tstar = tstar := sub_eq_zero.mp hfix
    have hh_u : h • (ep tstar : E) ∈ unstableSet F (ep tstar : E) := by
      have h1 := (hψ tstar htstar).2
      rw [hψ_eq] at h1
      exact mem_unstableSet_comm.mp h1
    have hh_eq1 : h = 1 := by
      by_contra hne
      exact deck_smul_notMem_unstableSet hr₁ hdeck_sep hsem hne (ep tstar : E) hh_u
    rw [hh_eq1, one_smul] at h_lt_a
    exact leafLt_asymm hlam hε hr₀ hcon_s hcon_u hpos hh hinc h_lt_a h_lt_a
  -- Step 5: `W_inf` is a nonempty open set disjoint from the dense `Γ`-orbit of `W^u(zhat)`.
  let W_inf : Set E :=
    {y : E | ∃ q' ∈ stableSet F x_inf, LeafLt F hpos x_inf q' ∧ y ∈ unstableSet F q'}
  have hW_inf_open : IsOpen W_inf :=
    isOpen_unstableSaturation_posRay hlam hε hr₀ hcon_s hcon_u hpos hh hinc x_inf
  have hW_inf_ne : W_inf.Nonempty := by
    let q₁ : E := hpos x_inf (realEquivEuclideanOne 1, 0)
    have hq₁_s : q₁ ∈ stableSet F x_inf := by
      have hloc : q₁ ∈ localStableSet F ε x_inf := by
        rw [mem_localStableSet_iff_chartCoordU_eq (hh x_inf).1
          ⟨(0, 0), (hh x_inf).2.1⟩ ⟨_, rfl⟩, chartCoordU_apply]
        calc chartCoordU (hpos x_inf) (hh x_inf).1.1 x_inf
            = chartCoordU (hpos x_inf) (hh x_inf).1.1 (hpos x_inf (0, 0)) :=
              congrArg _ (hh x_inf).2.1.symm
          _ = 0 := chartCoordU_apply (hh x_inf).1.1 0 0
      exact localStableSet_subset_stableSet_of_exp hlam hcon_s x_inf hloc
    have hq₁_lt : LeafLt F hpos x_inf q₁ := by
      apply leafLt_of_chartCoordS_lt hlam hε hr₀ hcon_s hcon_u hpos hh hinc
        ⟨(0, 0), (hh x_inf).2.1⟩ ⟨_, rfl⟩
      have hx_cs : chartCoordS (hpos x_inf) (hh x_inf).1.1 x_inf = 0 := by
        calc chartCoordS (hpos x_inf) (hh x_inf).1.1 x_inf
            = chartCoordS (hpos x_inf) (hh x_inf).1.1 (hpos x_inf (0, 0)) :=
              congrArg _ (hh x_inf).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      rw [hx_cs, chartCoordS_apply, realEquivEuclideanOne_apply]
      exact zero_lt_one
    exact ⟨q₁, q₁, hq₁_s, hq₁_lt, mem_unstableSet_self F q₁⟩
  obtain ⟨y, hy_W, hy_orb⟩ := (hdense zhat).inter_open_nonempty W_inf hW_inf_open hW_inf_ne
  obtain ⟨q', hq'_s, hq'_lt, hy_u_q'⟩ := hy_W
  simp only [Set.mem_iUnion, Set.mem_image] at hy_orb
  obtain ⟨g, hgΓ, w, hw_u, rfl⟩ := hy_orb
  obtain ⟨-, hgu⟩ := deck_preserves_stableSet_and_unstableSet hdeck_iso hsem g
  have hq'_orb : q' ∈ ⋃ g ∈ Γ, (fun x : E ↦ g • x) '' unstableSet F zhat := by
    have hq'_u : g⁻¹ • q' ∈ unstableSet F zhat := by
      have h1 : g⁻¹ • q' ∈ unstableSet F w :=
        (hgu w (g⁻¹ • q')).mpr (by rwa [smul_inv_smul, mem_unstableSet_comm])
      exact mem_unstableSet_trans hw_u h1
    exact Set.mem_iUnion₂.mpr ⟨g, hgΓ, g⁻¹ • q', hq'_u, smul_inv_smul g q'⟩
  exact hpos_ray_disj q' hq'_s hq'_lt hq'_orb

end LinkBHelpers

section GlobalLeafIntersection

/-- **Global Leaf Intersection Theorem (Link B)**: on the universal cover `E` of a compact
connected `n`-manifold (`n ≥ 2`) carrying a codimension-one uniform local product homeomorphism
`f`, every stable leaf `W^s(ft, x)` intersects every unstable leaf `W^u(ft, y)`. -/
theorem global_leaf_intersection
    {n : ℕ} (hn : 2 ≤ n) {M E : Type*} [MetricSpace M] [CompactSpace M]
    [ConnectedSpace M] [MetricSpace E] [CompleteSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] {P : E → M} (hP : IsCoveringMap P) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hP_lip : ∀ a b : E, dist (P a) (P b) ≤ dist a b)
    (hP_lift : ∀ (a : E) (y : M), dist (P a) y < r₁ → ∃! b : E, dist a b < r₁ ∧ P b = y)
    (hP_loc_iso : ∀ a b : E, dist a b < r₁ → dist a b = dist (P a) (P b))
    (hdeck_iso : ∀ g : deck P, Isometry (fun x : E ↦ g • x))
    (hdeck_sep : ∀ g : deck P, g ≠ 1 → ∀ a : E, r₁ ≤ dist a (g • a))
    {f : M ≃ₜ M} (_ : IsHyperbolicMetric f)
    (hsplit : HasUniformLocalProductSplit 1 (n - 1) f)
    {ft : E ≃ₜ E} (hsem : ∀ a : E, P (ft a) = f (P a))
    {lam ε r₀ : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hr₀ : 0 < r₀)
    (hcon_s : ∀ a b : E, b ∈ localStableSet ft ε a →
      ∀ k : ℕ, dist ((ft ^ (k : ℤ)) a) ((ft ^ (k : ℤ)) b) ≤ lam ^ k * dist a b)
    (hcon_u : ∀ a b : E, b ∈ localUnstableSet ft ε a →
      ∀ k : ℕ, dist ((ft ^ (-(k : ℤ))) a) ((ft ^ (-(k : ℤ))) b) ≤ lam ^ k * dist a b)
    (hpos : E → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n - 1)) → E)
    (hh : ∀ a : E, IsLocalProductChart 1 (n - 1) ft ε (hpos a) ∧ hpos a (0, 0) = a ∧
      Metric.ball a r₀ ⊆ Set.range (hpos a) ∧ Set.range (hpos a) ⊆ Metric.ball a (ε / 4))
    (hinc : ∀ a b : E, ∀ (_ : IsLocalProductChart 1 (n - 1) ft ε (hpos a))
      (hb : IsLocalProductChart 1 (n - 1) ft ε (hpos b)),
      ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) {t₁ t₂ : ℝ}, t₁ < t₂ →
        (∀ t ∈ Set.Icc t₁ t₂,
          hpos a (realEquivEuclideanOne t, y) ∈ Set.range (hpos b)) →
        chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₁, y)) <
          chartCoordS (hpos b) hb.1 (hpos a (realEquivEuclideanOne t₂, y))) :
    ∀ x y : E, (stableSet ft x ∩ unstableSet ft y).Nonempty := by
  have hu : 1 ≤ n - 1 := by omega
  obtain ⟨Γ, hΓ_mem, hΓ_idx, hΓ_norm⟩ :=
    exists_orientationPreservingDeck_subgroup hdeck_iso hsem hlam hε hr₀ hcon_s hcon_u
      hpos hh hinc
  have hdense : ∀ z₀ : E, Dense (⋃ g ∈ Γ, (fun x : E ↦ g • x) '' unstableSet ft z₀) :=
    dense_deck_orbit_unstableSet hu hP hr₁ hP_lip hP_lift hP_loc_iso hdeck_iso hdeck_sep hsem
      hsplit.isTwoSidedExpansive hsplit.hasTwoSidedShadowing hlam hε hr₀ hcon_s hcon_u
      hpos hh hinc Γ hΓ_mem hΓ_idx hΓ_norm
  -- First prove global holonomy for every triple `q ∈ W^u(p), z ∈ W^s(p)`.
  have htriple : ∀ p q z : E, q ∈ unstableSet ft p → z ∈ stableSet ft p →
      (unstableSet ft z ∩ stableSet ft q).Nonempty := by
    intro p q z hq_u hz_s
    by_contra hdisj
    obtain ⟨ep, hep0, hep_lt⟩ :=
      exists_centered_leafLt_stableSet_homeomorph hlam hε hr₀ hcon_s hcon_u hpos hh hinc p
    let tz : ℝ := ep.symm ⟨z, hz_s⟩
    have htz_eq : (ep tz : E) = z := congrArg Subtype.val (ep.apply_symm_apply ⟨z, hz_s⟩)
    rcases lt_trichotomy 0 tz with hpos_tz | h0 | hneg_tz
    · have hpz : LeafLt ft hpos p z := by simpa only [hep0, htz_eq] using hep_lt hpos_tz
      exact not_exists_pos_triple_disjoint hP hr₁ hP_lift hP_loc_iso hdeck_iso hdeck_sep hsem
        hlam hε hr₀ hcon_s hcon_u hpos hh hinc Γ hΓ_mem hΓ_idx hdense hq_u hz_s hpz hdisj
    · have hzp : z = p := by rw [← htz_eq, ← h0, hep0]
      exact hdisj ⟨q, hzp.symm ▸ hq_u, mem_stableSet_self ft q⟩
    · have hzp : LeafLt ft hpos z p := by simpa only [hep0, htz_eq] using hep_lt hneg_tz
      let hpos' := flipPosCharts hpos
      obtain ⟨hh', hinc'⟩ := flipPosCharts_spec hpos hh hinc
      have hflip : ∀ a b : E, LeafLt ft hpos' a b ↔ LeafLt ft hpos b a :=
        leafLt_flipPosCharts_iff hlam hε hr₀ hcon_s hcon_u hpos hh hinc
      have hΓ_mem' : ∀ g : deck P, g ∈ Γ ↔
          ∀ a b : E, LeafLt ft hpos' a b ↔ LeafLt ft hpos' (g • a) (g • b) := fun g ↦ by
        rw [hΓ_mem g]
        constructor
        · intro h a b; rw [hflip, hflip]; exact h b a
        · intro h a b; have h1 := h b a; rwa [hflip, hflip] at h1
      exact not_exists_pos_triple_disjoint hP hr₁ hP_lift hP_loc_iso hdeck_iso hdeck_sep hsem
        hlam hε hr₀ hcon_s hcon_u hpos' hh' hinc' Γ hΓ_mem' hΓ_idx hdense hq_u hz_s
        ((hflip p z).mpr hzp) hdisj
  -- For fixed `y`, `A := {x | (W^u(y) ∩ W^s(x)).Nonempty}` is nonempty, open, and closed.
  intro x y
  let A : Set E := {a : E | (unstableSet ft y ∩ stableSet ft a).Nonempty}
  have hA_open : IsOpen A :=
    isOpen_stableSaturation_unstableSet hlam hε hr₀ hcon_s hcon_u hpos hh hinc y
  have hA_closed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    intro a ha_cl
    obtain ⟨a', ha'A, ha'_dist⟩ := Metric.mem_closure_iff.mp ha_cl r₀ hr₀
    have ha'_in : a' ∈ Set.range (hpos a) :=
      (hh a).2.2.1 (by rwa [Metric.mem_ball, dist_comm])
    let q : E := hpos a (0, chartCoordU (hpos a) (hh a).1.1 a')
    have hq_u : q ∈ unstableSet ft a := by
      have hloc : q ∈ localUnstableSet ft ε a := by
        rw [mem_localUnstableSet_iff_chartCoordS_eq (hh a).1
          ⟨(0, 0), (hh a).2.1⟩ ⟨_, rfl⟩, chartCoordS_apply]
        calc chartCoordS (hpos a) (hh a).1.1 a
            = chartCoordS (hpos a) (hh a).1.1 (hpos a (0, 0)) := congrArg _ (hh a).2.1.symm
          _ = 0 := by rw [chartCoordS_apply]; rfl
      exact localUnstableSet_subset_unstableSet_of_exp hlam hcon_u a hloc
    have hq_s : q ∈ stableSet ft a' := by
      have hloc : q ∈ localStableSet ft ε a' := by
        rw [mem_localStableSet_iff_chartCoordU_eq (hh a).1 ha'_in ⟨_, rfl⟩,
          chartCoordU_apply]
      exact localStableSet_subset_stableSet_of_exp hlam hcon_s a' hloc
    obtain ⟨z, hz_u, hz_s⟩ := ha'A
    have hz_sq : z ∈ stableSet ft q :=
      mem_stableSet_trans (mem_stableSet_comm.mp hq_s) hz_s
    obtain ⟨w, hw_uz, hw_sa⟩ := htriple q a z (mem_unstableSet_comm.mp hq_u) hz_sq
    exact ⟨w, mem_unstableSet_trans hz_u hw_uz, hw_sa⟩
  have hA_univ : A = Set.univ :=
    (isClopen_iff.mp ⟨hA_closed, hA_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨y, y, mem_unstableSet_self ft y, mem_stableSet_self ft y⟩)
  have hxA : x ∈ A := hA_univ.symm ▸ Set.mem_univ x
  obtain ⟨w, hw_u, hw_s⟩ := hxA
  exact ⟨w, hw_s, hw_u⟩

end GlobalLeafIntersection

end

end Dynamics
