module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ArcTransitiveGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Praeger's Normal Quotient Theorem and Maximal Quotient Reduction

Proves Praeger's normal quotient theorem for finite connected $(G, s)$-arc-transitive simple graphs
($s \ge 2$) and the maximal normal quotient reduction to quasiprimitive or bipartite
bi-quasiprimitive actions (all (under standard Lean axioms)).

## Main declarations

- Orbit and local structure: `SimpleGraph.orbit_normalQuotientActionKer_eq`,
  `SimpleGraph.not_adj_of_orbitRelQuotient_eq_of_nontrivial`,
  `SimpleGraph.not_adj_of_orbitRelQuotient_eq`, `SimpleGraph.connected_normalQuotient`,
  `SimpleGraph.existsUnique_adj_of_normalQuotient_adj`,
  `SimpleGraph.neighborSetEquivNormalQuotient`, `SimpleGraph.isRegularOfDegree_normalQuotient`,
  `SimpleGraph.eq_one_of_smul_eq_normalQuotientActionKer`,
  `SimpleGraph.eq_one_of_smul_eq_normalSubgroup`,
  `SimpleGraph.isGroupSArcTransitive_normalQuotient`.
- Maximal quotient dichotomy & reduction: `SimpleGraph.normalQuotientActionKer_eq_of_maximal`,
  `SimpleGraph.natCard_orbitRelQuotient_normalQuotient_le_two_of_maximal`,
  `SimpleGraph.isBipartite_of_exists_normal_natCard_orbit_eq_two`,
  `SimpleGraph.isQuasiPreprimitive_or_isBipartite_and_isBiQuasiprimitive_of_maximal`,
  `SimpleGraph.exists_normalQuotient_quasiprimitive_or_bipartite`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)}

/-! ### 1. Praeger's Normal Quotient Theorem -/

/-- **Praeger's Normal Quotient Theorem (Orbit Equality)**: $K$ and $N$ have the same orbits. -/
theorem orbit_normalQuotientActionKer_eq (Γ : SimpleGraph V) {G : Subgroup (Γ ≃g Γ)}
    (N : Subgroup G) [N.Normal] (v : V) :
    MulAction.orbit (Γ.normalQuotientActionKer N) v = MulAction.orbit N v := by
  ext w; simp only [MulAction.mem_orbit_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨⟨n.1, Γ.le_normalQuotientActionKer N n.2⟩, hn⟩⟩
  rw [← hk]; exact Quotient.exact' ((Γ.mem_normalQuotientActionKer_iff_forall_vert N).mp k.2 v)

private lemma mk_sArc_one {u v : V} (hadj : Γ.Adj u v) :
    Γ.IsSArc 1 (fun i ↦ if (i : ℕ) = 0 then u else v) :=
  ⟨fun i ↦ match i with | ⟨0, _⟩ => hadj, fun _ _ hij ↦ by omega⟩

private lemma mk_sArc_two {v₁ u v₂ : V} (h1 : Γ.Adj v₁ u) (h2 : Γ.Adj u v₂) (hne : v₁ ≠ v₂) :
    Γ.IsSArc 2 (fun i ↦ if (i : ℕ) = 0 then v₁ else if (i : ℕ) = 1 then u else v₂) :=
  ⟨fun i ↦ match i with | ⟨0, _⟩ => h1 | ⟨1, _⟩ => h2, fun i j hij ↦ by
    have hi : (i : ℕ) = 0 := by omega
    have hj : (j : ℕ) = 2 := by omega
    simp only [hi, hj, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]; exact hne⟩

/-- **Praeger's Normal Quotient Theorem (Independent Orbits)**: if $N \trianglelefteq G$ has at
least two orbits, every $N$-orbit is an independent set. -/
theorem not_adj_of_orbitRelQuotient_eq_of_nontrivial {s : ℕ} (hconn : Γ.Connected)
    (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    [hnt : Nontrivial (MulAction.orbitRel.Quotient N V)]
    {u v : V} (horb : (⟦u⟧ : MulAction.orbitRel.Quotient N V) = ⟦v⟧) : ¬ Γ.Adj u v := by
  intro hadj; have hG1 := hG.mono le_rfl hG.1
  have hloc : ∀ w : V, Γ.Adj u w → (⟦w⟧ : MulAction.orbitRel.Quotient N V) = ⟦u⟧ := fun w hadjw ↦ by
    obtain ⟨g, hg⟩ := hG1.2.2.2.exists_smul_eq
      (SArc.mk _ (mk_sArc_one hadj)) (SArc.mk _ (mk_sArc_one hadjw))
    have hgu : (g : G) • u = u := DFunLike.congr_fun hg 0
    have hgv : (g : G) • v = w := DFunLike.congr_fun hg 1
    rw [← hgv, ← smul_orbitRelQuotient_mk N g, ← horb, smul_orbitRelQuotient_mk, hgu]
  have hall : ∀ {x y : V}, Γ.Adj x y → (⟦x⟧ : MulAction.orbitRel.Quotient N V) = ⟦y⟧ := by
    intro x y hxy; obtain ⟨h, hx⟩ := hG.2.2.1.exists_smul_eq u x
    have huy : Γ.Adj u ((h⁻¹ : G) • y) := by
      have h1 : Γ.Adj ((h⁻¹ : G) • x) ((h⁻¹ : G) • y) := (h⁻¹ : G).1.map_rel_iff.mpr hxy
      rwa [← hx, inv_smul_smul] at h1
    simpa only [smul_orbitRelQuotient_mk, smul_inv_smul, hx] using
      (congrArg (fun B : MulAction.orbitRel.Quotient N V ↦ (h : G) • B) (hloc _ huy)).symm
  have hwalk : ∀ {x y : V} (p : Γ.Walk x y), (⟦x⟧ : MulAction.orbitRel.Quotient N V) = ⟦y⟧ := by
    intro x y p; induction p with | nil => rfl | cons hs _ ih => exact (hall hs).trans ih
  obtain ⟨B₁, B₂, hBne⟩ := hnt
  refine Quotient.inductionOn₂' B₁ B₂ (fun x y hne ↦ hne ?_) hBne
  obtain ⟨p⟩ := hconn.preconnected x y; exact hwalk p

/-- **Praeger's Normal Quotient Theorem (Independent Orbits)**: for $|V / N| \ge 3$, each $N$-orbit
is an independent set. -/
theorem not_adj_of_orbitRelQuotient_eq [Finite V] {s : ℕ} (hconn : Γ.Connected)
    (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V))
    {u v : V} (horb : (⟦u⟧ : MulAction.orbitRel.Quotient N V) = ⟦v⟧) : ¬ Γ.Adj u v :=
  have : Nontrivial (MulAction.orbitRel.Quotient N V) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  not_adj_of_orbitRelQuotient_eq_of_nontrivial hconn hG N horb

/-- **Praeger's Normal Quotient Theorem (Connectedness)**: connectedness descends to $\Gamma_N$. -/
theorem connected_normalQuotient (hconn : Γ.Connected) (N : Subgroup G) :
    (Γ.normalQuotient N).Connected := by
  obtain ⟨v₀⟩ := hconn.nonempty; have : Nonempty (MulAction.orbitRel.Quotient N V) := ⟨⟦v₀⟧⟩
  refine Connected.mk fun B₁ B₂ ↦ Quotient.inductionOn₂ B₁ B₂ fun x y ↦ ?_
  obtain ⟨p⟩ := hconn.preconnected x y; induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hab _ ih =>
    by_cases hEq : (⟦a⟧ : MulAction.orbitRel.Quotient N V) = ⟦b⟧
    · rwa [hEq]
    · exact (normalQuotient_adj_mk_of_adj N hab hEq).reachable.trans ih

/-- **Praeger's Normal Quotient Theorem (Unique Neighbor in Adjacent Orbit)**: under $s \ge 2$ and
$|V / N| \ge 3$, every $u \in B$ has a unique neighbor in each adjacent orbit $B'$ of $\Gamma_N$. -/
theorem existsUnique_adj_of_normalQuotient_adj [Finite V] {s : ℕ} (hs : 2 ≤ s)
    (hconn : Γ.Connected) (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V))
    {B B' : MulAction.orbitRel.Quotient N V} (hadjB : (Γ.normalQuotient N).Adj B B')
    {u : V} (hu : (⟦u⟧ : MulAction.orbitRel.Quotient N V) = B) :
    ∃! v : V, (⟦v⟧ : MulAction.orbitRel.Quotient N V) = B' ∧ Γ.Adj u v := by
  subst hu; obtain ⟨_, u₀, v₀, hu₀, rfl, hadj₀⟩ := hadjB
  obtain ⟨n, hn⟩ := Quotient.exact' hu₀; have hnu : (n : G) • u = u₀ := hn
  set v₂ : V := (n : G)⁻¹ • v₀
  have hv₂B : (⟦v₂⟧ : MulAction.orbitRel.Quotient N V) = ⟦v₀⟧ := Quotient.sound' ⟨n⁻¹, rfl⟩
  have hadj₂ : Γ.Adj u v₂ := by
    have h : Γ.Adj ((n : G)⁻¹ • u₀) v₂ := ((n : G)⁻¹).1.map_rel_iff.mpr hadj₀
    rwa [← hnu, inv_smul_smul] at h
  refine ⟨v₂, ⟨hv₂B, hadj₂⟩, fun v₁ ⟨hv₁B, hadj₁⟩ ↦ ?_⟩; by_contra hne
  have hG2 := hG.mono (by omega) hs; have hG1 := hG.mono le_rfl hG.1
  have hsubU : ∀ w : V, Γ.Adj u w → (⟦w⟧ : MulAction.orbitRel.Quotient N V) = ⟦v₀⟧ := by
    intro w hadjw; by_cases hw1 : w = v₁
    · rwa [hw1]
    · obtain ⟨g, hg⟩ := hG2.2.2.2.exists_smul_eq (SArc.mk _ (mk_sArc_two hadj₁.symm hadj₂ hne))
        (SArc.mk _ (mk_sArc_two hadj₁.symm hadjw (Ne.symm hw1)))
      have hgv1 : (g : G) • v₁ = v₁ := DFunLike.congr_fun hg 0
      have hgv2 : (g : G) • v₂ = w := DFunLike.congr_fun hg 2
      rw [← hgv2, ← smul_orbitRelQuotient_mk N g, hv₂B, ← hv₁B,
        smul_orbitRelQuotient_mk, hgv1, hv₁B]
  have hsubV1 : ∀ w : V, Γ.Adj v₁ w → (⟦w⟧ : MulAction.orbitRel.Quotient N V) = ⟦u⟧ := by
    intro w hadjw
    obtain ⟨g, hg⟩ := hG1.2.2.2.exists_smul_eq (SArc.mk _ (mk_sArc_one hadj₁))
      (SArc.mk _ (mk_sArc_one hadj₁.symm))
    have hgu : (g : G) • u = v₁ := DFunLike.congr_fun hg 0
    have hgv1 : (g : G) • v₁ = u := DFunLike.congr_fun hg 1
    have hgw : Γ.Adj u ((g : G) • w) := by rw [← hgv1]; exact (g : G).1.map_rel_iff.mpr hadjw
    simpa only [smul_orbitRelQuotient_mk, inv_smul_smul, ← hv₁B, ← hgu] using
      congrArg (fun Q : MulAction.orbitRel.Quotient N V ↦ (g⁻¹ : G) • Q) (hsubU _ hgw)
  have horbStep : ∀ {a₀ b₀ x y : V},
      (∀ w : V, Γ.Adj a₀ w → (⟦w⟧ : MulAction.orbitRel.Quotient N V) = ⟦b₀⟧) →
      (⟦x⟧ : MulAction.orbitRel.Quotient N V) = ⟦a₀⟧ → Γ.Adj x y →
      (⟦y⟧ : MulAction.orbitRel.Quotient N V) = ⟦b₀⟧ := by
    intro a₀ b₀ x y hloc hx hxy; obtain ⟨m, hm⟩ := Quotient.exact' hx
    have hmx : (m : G) • a₀ = x := hm
    have hy : Γ.Adj a₀ (((m : G)⁻¹) • y) := by
      have h : Γ.Adj (((m : G)⁻¹) • x) (((m : G)⁻¹) • y) := ((m : G)⁻¹).1.map_rel_iff.mpr hxy
      rwa [← hmx, inv_smul_smul] at h
    have hmb : (m : G) • (⟦b₀⟧ : MulAction.orbitRel.Quotient N V) = ⟦b₀⟧ :=
      (Γ.mem_normalQuotientActionKer_iff N).mp (Γ.le_normalQuotientActionKer N m.2) ⟦b₀⟧
    simpa only [smul_orbitRelQuotient_mk, smul_inv_smul, hmb] using
      congrArg (fun Q : MulAction.orbitRel.Quotient N V ↦ (m : G) • Q) (hloc _ hy)
  have htwo : ∀ Q : MulAction.orbitRel.Quotient N V, Q = ⟦u⟧ ∨ Q = ⟦v₀⟧ := fun Q ↦
    Quotient.inductionOn' Q fun z ↦ by
      obtain ⟨p⟩ := hconn.preconnected u z
      have hwalk : ∀ {a b : V} (q : Γ.Walk a b),
          ((⟦a⟧ : MulAction.orbitRel.Quotient N V) = ⟦u⟧ ∨
            (⟦a⟧ : MulAction.orbitRel.Quotient N V) = ⟦v₀⟧) →
          ((⟦b⟧ : MulAction.orbitRel.Quotient N V) = ⟦u⟧ ∨
            (⟦b⟧ : MulAction.orbitRel.Quotient N V) = ⟦v₀⟧) := fun q hinit ↦ by
        induction q with
        | nil => exact hinit
        | cons hst _ ih => exact ih (hinit.elim (fun ha ↦ Or.inr (horbStep hsubU ha hst))
            fun ha ↦ Or.inl (horbStep hsubV1 (ha.trans hv₁B.symm) hst))
      exact hwalk p (Or.inl rfl)
  classical
  cases nonempty_fintype (MulAction.orbitRel.Quotient N V)
  have hsub : (Finset.univ : Finset (MulAction.orbitRel.Quotient N V)) ⊆ {⟦u⟧, ⟦v₀⟧} := fun Q _ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact htwo Q
  have hle2 : Nat.card (MulAction.orbitRel.Quotient N V) ≤ 2 := by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

/-- **Praeger's Normal Quotient Theorem (Local Bijection)**:
$\Gamma(u) \simeq \Gamma_N(\llbracket u \rrbracket)$. -/
noncomputable def neighborSetEquivNormalQuotient [Finite V] {s : ℕ} (hs : 2 ≤ s)
    (hconn : Γ.Connected) (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) (u : V) :
    Γ.neighborSet u ≃ (Γ.normalQuotient N).neighborSet ⟦u⟧ :=
  Equiv.ofBijective
    (fun w ↦ ⟨⟦w.1⟧, normalQuotient_adj_mk_of_adj N w.2
      (fun hEq ↦ not_adj_of_orbitRelQuotient_eq hconn hG N hcard hEq w.2)⟩)
    ⟨fun w₁ w₂ hEq ↦ Subtype.ext <|
        (existsUnique_adj_of_normalQuotient_adj hs hconn hG N hcard
          (normalQuotient_adj_mk_of_adj N w₂.2 fun h0 ↦
            not_adj_of_orbitRelQuotient_eq hconn hG N hcard h0 w₂.2) rfl).unique
          ⟨congrArg Subtype.val hEq, w₁.2⟩ ⟨rfl, w₂.2⟩,
     fun ⟨_, hadjB⟩ ↦
      let ⟨v, ⟨hvB, hadjv⟩, _⟩ :=
        existsUnique_adj_of_normalQuotient_adj hs hconn hG N hcard hadjB rfl
      ⟨⟨v, hadjv⟩, Subtype.ext hvB⟩⟩

/-- Coercion formula for `neighborSetEquivNormalQuotient`. -/
@[simp, grind =]
lemma neighborSetEquivNormalQuotient_coe_apply [Finite V] {s : ℕ} (hs : 2 ≤ s)
    (hconn : Γ.Connected) (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) (u : V) (w : Γ.neighborSet u) :
    (neighborSetEquivNormalQuotient hs hconn hG N hcard u w :
      MulAction.orbitRel.Quotient N V) = ⟦w.1⟧ := rfl

/-- **Praeger's Normal Quotient Theorem ($d$-Regularity)**: $\Gamma_N$ is $d$-regular. -/
theorem isRegularOfDegree_normalQuotient [Finite V] [Γ.LocallyFinite] {d s : ℕ} (hs : 2 ≤ s)
    (hconn : Γ.Connected) (hreg : Γ.IsRegularOfDegree d) (hG : Γ.IsGroupSArcTransitive G s)
    (N : Subgroup G) [N.Normal] (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V))
    [(Γ.normalQuotient N).LocallyFinite] : (Γ.normalQuotient N).IsRegularOfDegree d := fun B ↦
  Quotient.inductionOn' B fun u ↦ by
    rw [← (Γ.normalQuotient N).card_neighborSet_eq_degree,
      ← Fintype.card_congr (neighborSetEquivNormalQuotient hs hconn hG N hcard u),
      Γ.card_neighborSet_eq_degree, hreg u]

/-- **Praeger's Normal Quotient Theorem (Semiregularity of $K$)**: $K$ acts semiregularly on $V$. -/
theorem eq_one_of_smul_eq_normalQuotientActionKer [Finite V] {s : ℕ} (hs : 2 ≤ s)
    (hconn : Γ.Connected) (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V))
    (k : Γ.normalQuotientActionKer N) (v : V) (hfix : (k : G) • v = v) : k = 1 := by
  have hstep : ∀ {x y : V}, Γ.Adj x y → (k : G) • x = x → (k : G) • y = y := by
    intro x y hxy hkx
    have hky : Γ.Adj x ((k : G) • y) := hkx ▸ (k : G).1.map_rel_iff.mpr hxy
    let e := neighborSetEquivNormalQuotient hs hconn hG N hcard x
    have he : e ⟨(k : G) • y, hky⟩ = e ⟨y, hxy⟩ :=
      Subtype.ext ((Γ.mem_normalQuotientActionKer_iff_forall_vert N).mp k.2 y)
    exact congrArg Subtype.val (e.injective he)
  have hwalk : ∀ {x y : V} (p : Γ.Walk x y), (k : G) • x = x → (k : G) • y = y := fun p hkx ↦ by
    induction p with | nil => exact hkx | cons h _ ih => exact ih (hstep h hkx)
  refine Subtype.ext (eq_of_smul_eq_smul (α := V) fun x ↦ ?_)
  obtain ⟨p⟩ := hconn.preconnected v x; exact (hwalk p hfix).trans (one_smul G x).symm

/-- **Praeger's Normal Quotient Theorem (Semiregularity of $N$)**: $N$ acts semiregularly on $V$. -/
theorem eq_one_of_smul_eq_normalSubgroup [Finite V] {s : ℕ} (hs : 2 ≤ s) (hconn : Γ.Connected)
    (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V))
    (n : N) (v : V) (hfix : (n : G) • v = v) : n = 1 :=
  Subtype.ext <| congrArg (Subtype.val : Γ.normalQuotientActionKer N → G) <|
    eq_one_of_smul_eq_normalQuotientActionKer hs hconn hG N hcard
      ⟨n.1, Γ.le_normalQuotientActionKer N n.2⟩ v hfix

private lemma exists_sArc_lift_normalQuotient [Finite V] {s : ℕ} (hs : 2 ≤ s) (hconn : Γ.Connected)
    (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) :
    ∀ {t : ℕ}, 1 ≤ t → ∀ (B : (Γ.normalQuotient N).SArc t) (u₀ : V),
      (⟦u₀⟧ : MulAction.orbitRel.Quotient N V) = B 0 →
      ∃ γ : Γ.SArc t, ∀ i : Fin (t + 1), (⟦γ i⟧ : MulAction.orbitRel.Quotient N V) = B i := by
  intro t ht; induction t, ht using Nat.le_induction with
  | base =>
    intro B u₀ hu₀
    obtain ⟨u₁, ⟨hu₁, hadj⟩, _⟩ :=
      existsUnique_adj_of_normalQuotient_adj hs hconn hG N hcard (B.adj_castSucc_succ 0) hu₀
    exact ⟨SArc.mk _ (mk_sArc_one hadj), fun i ↦ match i with | 0 => hu₀ | 1 => hu₁⟩
  | succ k hk ih =>
    intro B u₀ hu₀; obtain ⟨γk, hγk⟩ := ih (B.truncate (Nat.le_succ k)) u₀ hu₀
    obtain ⟨w, ⟨hwB, hadjw⟩, _⟩ := existsUnique_adj_of_normalQuotient_adj hs hconn hG N hcard
      (B.adj_castSucc_succ (Fin.last k)) (hγk (Fin.last k))
    have hne : ∀ i : Fin (k + 1), (i : ℕ) + 1 = k → γk i ≠ w := fun i hi hEq ↦ by
      have hgi : (⟦γk i⟧ : MulAction.orbitRel.Quotient N V) =
          B (i.castLE (Nat.add_le_add_right (Nat.le_succ k) 1)) := hγk i
      exact B.ne_of_val_add_two_eq (i := i.castLE (Nat.add_le_add_right (Nat.le_succ k) 1))
        (j := Fin.last (k + 1)) (by simp only [Fin.val_castLE, Fin.val_last]; omega)
        (by rw [← hgi, hEq, hwB, Fin.succ_last])
    exact ⟨SArc.snoc γk w hadjw hne, fun i ↦ Fin.lastCases (by rw [SArc.snoc_last]; exact hwB)
      (fun j ↦ by rw [SArc.snoc_castSucc]; exact hγk j) i⟩

/-- **Praeger's Normal Quotient Theorem ($(G / K, s)$-Arc-Transitivity)**:
$\Gamma_N$ is $(\overline{G}, s)$-arc-transitive. -/
theorem isGroupSArcTransitive_normalQuotient [Finite V] {s : ℕ} (hs : 2 ≤ s) (hconn : Γ.Connected)
    (hG : Γ.IsGroupSArcTransitive G s) (N : Subgroup G) [N.Normal]
    (hcard : 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) :
    (Γ.normalQuotient N).IsGroupSArcTransitive (Γ.normalQuotientAutSubgroup N) s := by
  obtain ⟨γ₀⟩ := hG.2.1
  have hγ₀ : (Γ.normalQuotient N).IsSArc s (fun i ↦ ⟦γ₀ i⟧) :=
    ⟨fun i ↦ normalQuotient_adj_mk_of_adj N (γ₀.adj_castSucc_succ i)
        (fun hEq ↦ not_adj_of_orbitRelQuotient_eq hconn hG N hcard hEq (γ₀.adj_castSucc_succ i)),
      fun i j hij hEq ↦ by
        let mid : Fin (s + 1) := ⟨(i : ℕ) + 1, by omega⟩
        have hadj_i : Γ.Adj (γ₀ mid) (γ₀ i) := by
          have h := (γ₀.adj_castSucc_succ ⟨i, by omega⟩).symm
          rwa [show (⟨i, by omega⟩ : Fin s).castSucc = i from Fin.ext rfl] at h
        have hadj_j : Γ.Adj (γ₀ mid) (γ₀ j) := by
          have h := γ₀.adj_castSucc_succ ⟨(i : ℕ) + 1, by omega⟩
          rwa [show (⟨(i : ℕ) + 1, by omega⟩ : Fin s).succ = j from Fin.ext (by simp; omega)] at h
        let e := neighborSetEquivNormalQuotient hs hconn hG N hcard (γ₀ mid)
        have he : e ⟨γ₀ i, hadj_i⟩ = e ⟨γ₀ j, hadj_j⟩ := Subtype.ext hEq
        exact γ₀.ne_of_val_add_two_eq hij (congrArg Subtype.val (e.injective he))⟩
  refine ⟨hG.1, ⟨SArc.mk _ hγ₀⟩,
    ⟨fun B₁ B₂ ↦ Quotient.inductionOn₂ B₁ B₂ fun u v ↦
      let ⟨g, hg⟩ := hG.2.2.1.exists_smul_eq u v
      ⟨⟨Γ.normalQuotientAutHom N g, ⟨g, rfl⟩⟩, congrArg Quotient.mk'' hg⟩⟩,
    ⟨fun C₁ C₂ ↦ by
      obtain ⟨v₁, hv₁⟩ := Quotient.exists_rep (C₁ 0); obtain ⟨v₂, hv₂⟩ := Quotient.exists_rep (C₂ 0)
      obtain ⟨γ₁, hγ₁⟩ := exists_sArc_lift_normalQuotient hs hconn hG N hcard hG.1 C₁ v₁ hv₁
      obtain ⟨γ₂, hγ₂⟩ := exists_sArc_lift_normalQuotient hs hconn hG N hcard hG.1 C₂ v₂ hv₂
      obtain ⟨g, hg⟩ := hG.2.2.2.exists_smul_eq γ₁ γ₂
      refine ⟨⟨Γ.normalQuotientAutHom N g, ⟨g, rfl⟩⟩, SArc.ext fun i ↦ ?_⟩
      calc (Γ.normalQuotientAutHom N g) (C₁ i) = g • ⟦γ₁ i⟧ := by
            rw [← hγ₁ i, normalQuotientAutHom_apply]
        _ = ⟦γ₂ i⟧ := by rw [smul_orbitRelQuotient_mk, show g • γ₁ i = γ₂ i from
            DFunLike.congr_fun hg i]
        _ = C₂ i := hγ₂ i⟩⟩

/-! ### 2. Maximal Normal Quotient Dichotomy and Reduction -/

attribute [local instance] SimpleGraph.normalQuotientLocallyFinite

/-- For $K \trianglelefteq G$ maximal with $|V / K| \ge 3$, `normalQuotientActionKer K = K`. -/
theorem normalQuotientActionKer_eq_of_maximal {K : Subgroup G} [K.Normal]
    (hmax : Maximal
      (fun N : Subgroup G ↦ N.Normal ∧ 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) K) :
    Γ.normalQuotientActionKer K = K := by
  let e : MulAction.orbitRel.Quotient (Γ.normalQuotientActionKer K) V ≃
      MulAction.orbitRel.Quotient K V :=
    { toFun := Quotient.lift (fun v ↦ ⟦v⟧) fun _ _ h ↦ Quotient.sound' (MulAction.mem_orbit_iff.mp
        ((Γ.orbit_normalQuotientActionKer_eq K _).subset (MulAction.mem_orbit_iff.mpr h)))
      invFun := Quotient.lift (fun v ↦ ⟦v⟧) fun _ _ ⟨k, hk⟩ ↦
        Quotient.sound' ⟨⟨k.1, Γ.le_normalQuotientActionKer K k.2⟩, hk⟩
      left_inv := Quotient.ind fun _ ↦ rfl, right_inv := Quotient.ind fun _ ↦ rfl }
  refine le_antisymm (hmax.le_of_ge ⟨inferInstance, ?_⟩ (Γ.le_normalQuotientActionKer K))
    (Γ.le_normalQuotientActionKer K)
  rw [Nat.card_congr e]; exact hmax.prop.2

private lemma le_comap_rangeRestrict_normalQuotientAutHom (K : Subgroup G) [K.Normal]
    (M : Subgroup (Γ.normalQuotientAutSubgroup K)) :
    K ≤ M.comap (Γ.normalQuotientAutHom K).rangeRestrict := fun k hk ↦ by
  have hker : k ∈ (Γ.normalQuotientAutHom K).ker := by
    rw [Γ.ker_normalQuotientAutHom K]; exact Γ.le_normalQuotientActionKer K hk
  have h1 : (Γ.normalQuotientAutHom K).rangeRestrict k = 1 :=
    Subtype.ext (MonoidHom.mem_ker.mp hker)
  exact Subgroup.mem_comap.mpr (h1.symm ▸ M.one_mem)

private def orbitRelQuotientComapNormalQuotientEquiv (K : Subgroup G) [K.Normal]
    (M : Subgroup (Γ.normalQuotientAutSubgroup K)) :
    MulAction.orbitRel.Quotient (M.comap (Γ.normalQuotientAutHom K).rangeRestrict) V ≃
      MulAction.orbitRel.Quotient M (MulAction.orbitRel.Quotient K V) where
  toFun := Quotient.lift (fun v ↦ ⟦(⟦v⟧ : MulAction.orbitRel.Quotient K V)⟧) fun _ _ ⟨l, hl⟩ ↦
    Quotient.sound' ⟨⟨(Γ.normalQuotientAutHom K).rangeRestrict l.1, l.2⟩,
      congrArg (fun x : V ↦ (⟦x⟧ : MulAction.orbitRel.Quotient K V)) hl⟩
  invFun := Quotient.lift (Quotient.lift (fun v ↦ ⟦v⟧) fun _ _ ⟨k, hk⟩ ↦
      Quotient.sound' ⟨⟨k.1, le_comap_rangeRestrict_normalQuotientAutHom K M k.2⟩, hk⟩)
    fun B₁ B₂ ⟨m, hm⟩ ↦ Quotient.inductionOn₂' B₁ B₂ (fun u v huv ↦ by
      obtain ⟨g, hg⟩ := (Γ.normalQuotientAutHom K).rangeRestrict_surjective m.1
      have hgB : (⟦u⟧ : MulAction.orbitRel.Quotient K V) = ⟦g • v⟧ := by
        have hmB : (m.1 : Γ.normalQuotient K ≃g Γ.normalQuotient K) ⟦v⟧ = ⟦u⟧ := huv
        rw [← hmB, ← hg]; rfl
      obtain ⟨k, hk⟩ := Quotient.exact' hgB
      have hkg : (k : G) * g ∈ M.comap (Γ.normalQuotientAutHom K).rangeRestrict :=
        Subgroup.mul_mem _ (le_comap_rangeRestrict_normalQuotientAutHom K M k.2)
          (Subgroup.mem_comap.mpr (hg.symm ▸ m.2))
      exact Quotient.sound' ⟨⟨(k : G) * g, hkg⟩, (mul_smul (k : G) g v).trans hk⟩) hm
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := Quotient.ind (Quotient.ind fun _ ↦ rfl)

/-- Under maximality of $K \trianglelefteq G$ with $|V / K| \ge 3$, every nontrivial normal
$M \trianglelefteq \overline{G}$ has at most two orbits on $V / K$. -/
theorem natCard_orbitRelQuotient_normalQuotient_le_two_of_maximal {K : Subgroup G} [K.Normal]
    (hmax : Maximal
      (fun N : Subgroup G ↦ N.Normal ∧ 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) K)
    (M : Subgroup (Γ.normalQuotientAutSubgroup K)) [hM : M.Normal] (hMne : M ≠ ⊥) :
    Nat.card (MulAction.orbitRel.Quotient M (MulAction.orbitRel.Quotient K V)) ≤ 2 := by
  have hLnorm : (M.comap (Γ.normalQuotientAutHom K).rangeRestrict).Normal :=
    ⟨fun l hl g ↦ Subgroup.mem_comap.mpr <| by
      let φ : G →* Γ.normalQuotientAutSubgroup K := (Γ.normalQuotientAutHom K).rangeRestrict
      change φ (g * l * g⁻¹) ∈ M; rw [map_mul, map_mul, map_inv]
      exact hM.conj_mem _ (Subgroup.mem_comap.mp hl) (φ g)⟩
  have hnotLE : ¬ M.comap (Γ.normalQuotientAutHom K).rangeRestrict ≤ K := fun hle ↦ hMne <| by
    rw [eq_bot_iff]; intro m hm
    obtain ⟨g, hg⟩ := (Γ.normalQuotientAutHom K).rangeRestrict_surjective m
    have hgK : g ∈ K := hle (Subgroup.mem_comap.mpr (hg.symm ▸ hm))
    rw [← normalQuotientActionKer_eq_of_maximal hmax, ← Γ.ker_normalQuotientAutHom K] at hgK
    exact Subgroup.mem_bot.mpr (hg ▸ Subtype.ext (MonoidHom.mem_ker.mp hgK))
  have hlt3 : ¬ 3 ≤ Nat.card
      (MulAction.orbitRel.Quotient (M.comap (Γ.normalQuotientAutHom K).rangeRestrict) V) :=
    fun h3 ↦ hnotLE (hmax.le_of_ge ⟨hLnorm, h3⟩ (le_comap_rangeRestrict_normalQuotientAutHom K M))
  rw [← Nat.card_congr (orbitRelQuotientComapNormalQuotientEquiv K M)]; omega

/-- If $M \trianglelefteq G$ has two orbits on a finite connected $(G, s)$-arc-transitive graph,
then $\Gamma$ is bipartite. -/
theorem isBipartite_of_exists_normal_natCard_orbit_eq_two [Finite V] {s : ℕ} (hconn : Γ.Connected)
    (hG : Γ.IsGroupSArcTransitive G s) (M : Subgroup G) [M.Normal]
    (hcard2 : Nat.card (MulAction.orbitRel.Quotient M V) = 2) : Γ.IsBipartite := by
  have : Nontrivial (MulAction.orbitRel.Quotient M V) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let e : MulAction.orbitRel.Quotient M V ≃ Fin 2 := Finite.equivFinOfCardEq hcard2
  exact ⟨SimpleGraph.Coloring.mk (fun v ↦ e ⟦v⟧) fun hadj hcol ↦
    Γ.not_adj_of_orbitRelQuotient_eq_of_nontrivial hconn hG M (e.injective hcol) hadj⟩

/-- **Praeger's Quasiprimitive / Bipartite Bi-Quasiprimitive Dichotomy** for maximal $K$. -/
theorem isQuasiPreprimitive_or_isBipartite_and_isBiQuasiprimitive_of_maximal [Finite V] {s : ℕ}
    (hs : 2 ≤ s) (hconn : Γ.Connected) (hG : Γ.IsGroupSArcTransitive G s) {K : Subgroup G}
    [K.Normal] (hmax : Maximal
      (fun N : Subgroup G ↦ N.Normal ∧ 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) K) :
    MulAction.IsQuasiPreprimitive
        (Γ.normalQuotientAutSubgroup K) (MulAction.orbitRel.Quotient K V) ∨
      ((Γ.normalQuotient K).IsBipartite ∧ MulAction.IsBiQuasiprimitive
        (Γ.normalQuotientAutSubgroup K) (MulAction.orbitRel.Quotient K V)) := by
  have hGK := Γ.isGroupSArcTransitive_normalQuotient hs hconn hG K hmax.prop.2
  have hconnK := Γ.connected_normalQuotient hconn K; obtain ⟨B₀⟩ := hconnK.nonempty
  by_cases hex : ∃ M : Subgroup (Γ.normalQuotientAutSubgroup K), M.Normal ∧ M ≠ ⊥ ∧
      Nat.card (MulAction.orbitRel.Quotient M (MulAction.orbitRel.Quotient K V)) = 2
  · right; obtain ⟨M, hMN, hMne, hM2⟩ := hex; have := hMN
    exact ⟨isBipartite_of_exists_normal_natCard_orbit_eq_two hconnK hGK M hM2, hGK.2.2.1,
      fun N hNN hNne ↦
        have := hNN; natCard_orbitRelQuotient_normalQuotient_le_two_of_maximal hmax N hNne,
      M, hMN, hMne, hM2⟩
  · left; push Not at hex
    refine { toIsPretransitive := hGK.2.2.1, isPretransitive_of_normal := fun {M} hMN hfix ↦ ?_ }
    have hMne : M ≠ ⊥ := fun hbot ↦ hfix (by
      ext B; simp only [Set.mem_univ, iff_true, MulAction.mem_fixedPoints]
      rintro ⟨m, hm⟩; rw [hbot, Subgroup.mem_bot] at hm; rw [Subgroup.mk_smul, hm, one_smul])
    have : Nonempty (MulAction.orbitRel.Quotient M (MulAction.orbitRel.Quotient K V)) := ⟨⟦B₀⟧⟩
    have hle2 := natCard_orbitRelQuotient_normalQuotient_le_two_of_maximal hmax M hMne
    have hne2 := hex M hMN hMne
    have hpos : 0 < Nat.card (MulAction.orbitRel.Quotient M (MulAction.orbitRel.Quotient K V)) :=
      Nat.card_pos
    have hsub : Subsingleton (MulAction.orbitRel.Quotient M (MulAction.orbitRel.Quotient K V)) :=
      Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨fun B₁ B₂ ↦ Quotient.exact' (Subsingleton.elim (⟦B₂⟧ :
      MulAction.orbitRel.Quotient M (MulAction.orbitRel.Quotient K V)) ⟦B₁⟧)⟩

/-- **Praeger's Maximal Normal Quotient Reduction (under standard Lean axioms)**: every finite
connected $d$-regular
($d \ge 3$) $(G, s)$-arc-transitive graph ($s \ge 2$) admits a maximal normal $K \trianglelefteq G$
with $|V / K| \ge 3$ whose quotient $\Gamma_K$ is quasiprimitive or bipartite bi-quasiprimitive. -/
theorem exists_normalQuotient_quasiprimitive_or_bipartite [Finite V] [Γ.LocallyFinite] {d s : ℕ}
    (hd : 3 ≤ d) (hs : 2 ≤ s) (hconn : Γ.Connected) (hreg : Γ.IsRegularOfDegree d)
    (hG : Γ.IsGroupSArcTransitive G s) :
    (∃ K : Subgroup G, Maximal
      (fun N : Subgroup G ↦ N.Normal ∧ 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) K) ∧
    ∀ (K : Subgroup G) [K.Normal], Maximal
        (fun N : Subgroup G ↦ N.Normal ∧ 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)) K →
      3 ≤ Nat.card (MulAction.orbitRel.Quotient K V) ∧ Γ.normalQuotientActionKer K = K ∧
      (Γ.normalQuotient K).Connected ∧ (Γ.normalQuotient K).IsRegularOfDegree d ∧
      (Γ.normalQuotient K).IsGroupSArcTransitive (Γ.normalQuotientAutSubgroup K) s ∧
      FaithfulSMul (Γ.normalQuotientAutSubgroup K) (MulAction.orbitRel.Quotient K V) ∧
      (MulAction.IsQuasiPreprimitive
          (Γ.normalQuotientAutSubgroup K) (MulAction.orbitRel.Quotient K V) ∨
        ((Γ.normalQuotient K).IsBipartite ∧ MulAction.IsBiQuasiprimitive
          (Γ.normalQuotientAutSubgroup K) (MulAction.orbitRel.Quotient K V))) := by
  have : Nonempty V := hconn.nonempty
  have hbot : (⊥ : Subgroup G) ∈
      {N : Subgroup G | N.Normal ∧ 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)} := by
    refine ⟨inferInstance, ?_⟩
    let ebot : MulAction.orbitRel.Quotient (⊥ : Subgroup G) V ≃ V :=
      { toFun := Quotient.lift id fun a b ⟨g, hg⟩ ↦ by
          have hs : (g : G) • b = a := hg; rw [Subgroup.mem_bot.mp g.2, one_smul] at hs
          exact hs.symm
        invFun := Quotient.mk'', left_inv := Quotient.ind fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr ebot]; cases nonempty_fintype V; obtain ⟨v⟩ := ‹Nonempty V›
    have hlt : Fintype.card (Γ.neighborSet v) < Fintype.card V :=
      Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective fun hsurj ↦ by
        obtain ⟨⟨w, hadj⟩, hw⟩ := hsurj v; exact Γ.loopless.irrefl v (hw ▸ hadj)
    rw [Γ.card_neighborSet_eq_degree, hreg v, ← Nat.card_eq_fintype_card] at hlt; omega
  have : Finite (Γ ≃g Γ) :=
    Finite.of_injective (fun f : Γ ≃g Γ ↦ (f : V → V)) DFunLike.coe_injective
  have : Finite G := Subtype.finite
  have : Finite (Subgroup G) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let S : Set (Subgroup G) :=
    {N : Subgroup G | N.Normal ∧ 3 ≤ Nat.card (MulAction.orbitRel.Quotient N V)}
  exact ⟨Set.Finite.exists_maximal S.toFinite ⟨⊥, hbot⟩, fun K _ hmax ↦
    ⟨hmax.prop.2, Γ.normalQuotientActionKer_eq_of_maximal hmax, Γ.connected_normalQuotient hconn K,
      Γ.isRegularOfDegree_normalQuotient hs hconn hreg hG K hmax.prop.2,
      Γ.isGroupSArcTransitive_normalQuotient hs hconn hG K hmax.prop.2, inferInstance,
      Γ.isQuasiPreprimitive_or_isBipartite_and_isBiQuasiprimitive_of_maximal hs hconn hG hmax⟩⟩

end SimpleGraph
