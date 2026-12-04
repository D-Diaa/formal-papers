module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import Mathlib.GroupTheory.RegularWreathProduct

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink
import TauCeti.GroupTheory.Solvable

/-!
# Alternating Insoluble Series and Insoluble Length of Finite Groups

This module develops finite direct products of finite nonabelian simple groups
(`PaperLib.Group.IsNonabelianSimpleProd`), alternating insoluble series
(`PaperLib.Group.IsAlternatingInsolubleSeries`), and the insoluble length
`PaperLib.Group.insolubleLength` of a finite group, together with concrete witnesses establishing
unboundedness via iterated regular wreath products with $A_5$. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Group.IsNonabelianSimpleProd`: finite direct products of finite nonabelian simple
  groups.
- `PaperLib.Group.IsAlternatingInsolubleSeries`: alternating normal series whose even factors are
  solvable and whose odd factors are finite direct products of finite nonabelian simple groups.
- `PaperLib.Group.insolubleLength`: the insoluble length $\lambda(K)$ of a group $K$.
- `PaperLib.Group.iterWreathA5`, `PaperLib.Group.instGroupIterWreathA5`,
  `PaperLib.Group.instFiniteIterWreathA5`: iterated regular wreath products with $A_5$.

## Main results

- `PaperLib.Group.isNonabelianSimpleProd_def`, `PaperLib.Group.isNonabelianSimpleProd_iff`,
  `PaperLib.Group.IsNonabelianSimpleProd.finite`,
  `PaperLib.Group.IsNonabelianSimpleProd.of_subsingleton`,
  `PaperLib.Group.IsNonabelianSimpleProd.of_isNonabelianSimple`,
  `PaperLib.Group.IsNonabelianSimpleProd.of_mulEquiv`,
  `PaperLib.MulEquiv.isNonabelianSimpleProd_iff`,
  `PaperLib.Group.IsNonabelianSimpleProd.prod`, `PaperLib.Group.IsNonabelianSimpleProd.pi`:
  closure properties of finite direct products of finite nonabelian simple groups.
- `PaperLib.Pi.range_mulSingle_le_of_normal_of_apply_ne_one`,
  `PaperLib.Pi.mem_normal_iff_forall_ne_one`, `PaperLib.Pi.normal_eq_setOf_isNonabelianSimple`,
  `PaperLib.Pi.mem_centralizer_normal_iff`, `PaperLib.Group.IsNonabelianSimpleProd.quotient`,
  `PaperLib.Group.IsNonabelianSimpleProd.inf_centralizer_eq_bot`,
  `PaperLib.Group.IsNonabelianSimpleProd.sup_centralizer_eq_top`,
  `PaperLib.Group.IsNonabelianSimpleProd.exists_isComplement_of_normal`,
  `PaperLib.Subgroup.isNonabelianSimpleProd_socle_of_solvableRadical_eq_bot`: normal subgroup
  classification, quotients, normal complements via centralizers, and socle structure when
  $R(K) = \bot$.
- `PaperLib.Group.isAlternatingInsolubleSeries_def`,
  `PaperLib.Group.isAlternatingInsolubleSeries_iff`,
  `PaperLib.MulEquiv.isAlternatingInsolubleSeries_map_iff`,
  `PaperLib.Group.exists_isAlternatingInsolubleSeries`, `PaperLib.Group.insolubleLength_def`,
  `PaperLib.Group.exists_isAlternatingInsolubleSeries_insolubleLength`,
  `PaperLib.Group.insolubleLength_le_iff`, `PaperLib.Group.insolubleLength_eq_zero_of_isSolvable`,
  `PaperLib.Group.insolubleLength_eq_zero_iff`, `PaperLib.MulEquiv.insolubleLength_eq`,
  `PaperLib.Group.insolubleLength_le_of_surjective`: alternating insoluble series, insoluble length,
  solvability characterization, isomorphism invariance, and quotient monotonicity.
- `PaperLib.Group.insolubleLength_alternatingGroup_fin_five`,
  `PaperLib.Group.succ_insolubleLength_le_regularWreathProduct`,
  `PaperLib.Group.le_insolubleLength_iterWreathA5`: exact computation $\lambda(A_5) = 1$,
  wreath-product lower bound, and groups of arbitrarily large insoluble length.

## References

- E. I. Khukhro and P. Shumyatsky, *Nonsoluble and non-$p$-soluble length of finite groups*, Israel
  J. Math. 207 (2015), 507–525, `doi:10.1007/s11856-015-1180-x`.
- J. S. Wilson, *On the structure of compact torsion groups*, Monatsh. Math. 96 (1983), 57–66,
  `doi:10.1007/bf01298934`.
- R. M. Guralnick and G. Tracey, *On the generalized Fitting height and insoluble length of finite
  groups*, Bull. London Math. Soc. 52 (2020), 924–931, `doi:10.1112/blms.12372`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Springer, 1996,
  `doi:10.1007/978-1-4419-8594-1`.
-/

public section

open scoped commutatorElement

namespace PaperLib

universe u v w

/-! ### Direct products of finite nonabelian simple groups -/

section NonabelianSimpleProd

/-- A group $G$ is a *finite direct product of finite nonabelian simple groups* if $G \simeq^*
\prod_{i=0}^{k-1} S_i$ for some $k \in \mathbb{N}$ and finite nonabelian simple groups $S_i$. -/
@[expose]
def Group.IsNonabelianSimpleProd (G : Type u) [Group G] : Prop :=
  ∃ (k : ℕ) (S : Fin k → Type u) (_ : ∀ i, Group (S i)),
    (∀ i, Finite (S i) ∧ _root_.Group.IsNonabelianSimple (S i)) ∧ Nonempty (G ≃* (∀ i, S i))

/-- Definitional equality unfolding `PaperLib.Group.IsNonabelianSimpleProd`. -/
theorem Group.isNonabelianSimpleProd_def (G : Type u) [Group G] :
    Group.IsNonabelianSimpleProd G =
      ∃ (k : ℕ) (S : Fin k → Type u) (_ : ∀ i, Group (S i)),
        (∀ i, Finite (S i) ∧ _root_.Group.IsNonabelianSimple (S i)) ∧
          Nonempty (G ≃* (∀ i, S i)) := rfl

/-- Characterization of `PaperLib.Group.IsNonabelianSimpleProd` as an isomorphism to a finite
product of finite nonabelian simple groups. -/
@[grind =]
theorem Group.isNonabelianSimpleProd_iff {G : Type u} [Group G] :
    Group.IsNonabelianSimpleProd G ↔
      ∃ (k : ℕ) (S : Fin k → Type u) (_ : ∀ i, Group (S i)),
        (∀ i, Finite (S i) ∧ _root_.Group.IsNonabelianSimple (S i)) ∧
          Nonempty (G ≃* (∀ i, S i)) :=
  Iff.rfl

/-- Every finite direct product of finite nonabelian simple groups is finite. -/
theorem Group.IsNonabelianSimpleProd.finite {G : Type u} [Group G]
    (hG : Group.IsNonabelianSimpleProd G) : Finite G := by
  obtain ⟨_, S, _, hS, ⟨e⟩⟩ := hG
  have : ∀ i, Finite (S i) := fun i ↦ (hS i).1
  exact Finite.of_equiv _ e.symm.toEquiv

/-- Every trivial group satisfies `PaperLib.Group.IsNonabelianSimpleProd` (as the empty product
$k = 0$). -/
theorem Group.IsNonabelianSimpleProd.of_subsingleton {G : Type u} [Group G] [Subsingleton G] :
    Group.IsNonabelianSimpleProd G := by
  let S : Fin 0 → Type u := Fin.elim0
  let _ : ∀ i, Group (S i) := fun i ↦ i.elim0
  refine ⟨0, S, inferInstance, fun i ↦ i.elim0, ⟨?_⟩⟩
  exact
    { toFun := fun _ i ↦ i.elim0
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ funext fun i ↦ i.elim0
      map_mul' := fun _ _ ↦ funext fun i ↦ i.elim0 }

/-- Every finite nonabelian simple group satisfies `PaperLib.Group.IsNonabelianSimpleProd`
($k = 1$). -/
theorem Group.IsNonabelianSimpleProd.of_isNonabelianSimple {G : Type u} [Group G] [Finite G]
    [hG : _root_.Group.IsNonabelianSimple G] : Group.IsNonabelianSimpleProd G :=
  ⟨1, fun _ ↦ G, fun _ ↦ inferInstance, fun _ ↦ ⟨‹_›, hG⟩,
    ⟨{ toFun := fun x _ ↦ x
       invFun := fun f ↦ f 0
       left_inv := fun _ ↦ rfl
       right_inv := fun f ↦ funext fun i ↦ Subsingleton.elim i 0 ▸ rfl
       map_mul' := fun _ _ ↦ rfl }⟩⟩

/-- Group isomorphisms preserve `PaperLib.Group.IsNonabelianSimpleProd` across universes. -/
theorem Group.IsNonabelianSimpleProd.of_mulEquiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (hG : Group.IsNonabelianSimpleProd G₁) (e : G₁ ≃* G₂) : Group.IsNonabelianSimpleProd G₂ := by
  classical
  obtain ⟨k, S, _, hS, ⟨e₁⟩⟩ := hG
  have (i : Fin k) : Finite (S i) := (hS i).1
  choose T instT hFin hMul using fun i ↦ Finite.exists_type_univ_nonempty_mulEquiv.{u, v} (S i)
  let eProd : (∀ i, S i) ≃* (∀ i, T i) :=
    @_root_.MulEquiv.piCongrRight (Fin k) S T (fun _ ↦ inferInstance) (fun i ↦ (instT i).toMul)
      fun i ↦ (hMul i).some
  refine ⟨k, T, instT, fun i ↦ ⟨@Fintype.finite (T i) (hFin i), ?_⟩,
    ⟨@_root_.MulEquiv.trans _ _ _ _ _ (@_root_.Pi.instMul (Fin k) T (fun i ↦ (instT i).toMul))
      (e.symm.trans e₁) eProd⟩⟩
  exact @_root_.Group.IsNonabelianSimple.of_mulEquiv (S i) (T i) _ (instT i) (hS i).2
    (hMul i).some

/-- Two isomorphic groups simultaneously satisfy `PaperLib.Group.IsNonabelianSimpleProd`. -/
theorem MulEquiv.isNonabelianSimpleProd_iff {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : Group.IsNonabelianSimpleProd G₁ ↔ Group.IsNonabelianSimpleProd G₂ :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Direct products over a finite index type preserve `PaperLib.Group.IsNonabelianSimpleProd`. -/
theorem Group.IsNonabelianSimpleProd.pi {ι : Type w} [Finite ι] {G : ι → Type u}
    [∀ i, Group (G i)] (hG : ∀ i, Group.IsNonabelianSimpleProd (G i)) :
    Group.IsNonabelianSimpleProd (∀ i, G i) := by
  classical
  choose k S instS hS he using hG
  have (i : ι) (j : Fin (k i)) : Finite (S i j) := (hS i j).1
  let eIdx : (Σ i : ι, Fin (k i)) ≃ Fin (Nat.card (Σ i : ι, Fin (k i))) := Finite.equivFin _
  let m := Nat.card (Σ i : ι, Fin (k i))
  let T : Fin m → Type (max w u) := fun r ↦ Shrink.{max w u} (S (eIdx.symm r).1 (eIdx.symm r).2)
  let eCurry : (∀ i, ∀ j : Fin (k i), S i j) ≃* (∀ p : Σ i, Fin (k i), S p.1 p.2) :=
    { toFun := fun f p ↦ f p.1 p.2
      invFun := fun g i j ↦ g ⟨i, j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eLeft : (∀ p : Σ i, Fin (k i), S p.1 p.2) ≃*
      (∀ r : Fin m, S (eIdx.symm r).1 (eIdx.symm r).2) :=
    { Equiv.piCongrLeft' (fun p : Σ i, Fin (k i) ↦ S p.1 p.2) eIdx with
      map_mul' := fun _ _ ↦ rfl }
  let eShr (r : Fin m) : S (eIdx.symm r).1 (eIdx.symm r).2 ≃* T r :=
    (Shrink.mulEquiv : T r ≃* S (eIdx.symm r).1 (eIdx.symm r).2).symm
  let eAll : (∀ i, G i) ≃* (∀ r : Fin m, T r) :=
    ((_root_.MulEquiv.piCongrRight fun i ↦ (he i).some).trans eCurry).trans
      (eLeft.trans (_root_.MulEquiv.piCongrRight eShr))
  refine ⟨m, T, inferInstance, fun r ↦ ?_, ⟨eAll⟩⟩
  have : _root_.Group.IsNonabelianSimple (S (eIdx.symm r).1 (eIdx.symm r).2) := (hS _ _).2
  exact ⟨inferInstance, _root_.Group.IsNonabelianSimple.of_mulEquiv (eShr r)⟩

@[reducible]
private def boolProdType (A B : Type w) : Bool → Type w
  | true => A
  | false => B

@[instance_reducible]
private def boolProdGroup (A B : Type w) [Group A] [Group B] :
    ∀ b : Bool, Group (boolProdType A B b)
  | true => inferInstanceAs (Group A)
  | false => inferInstanceAs (Group B)

/-- Binary direct products preserve `PaperLib.Group.IsNonabelianSimpleProd`. -/
theorem Group.IsNonabelianSimpleProd.prod {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : Group.IsNonabelianSimpleProd G) (hH : Group.IsNonabelianSimpleProd H) :
    Group.IsNonabelianSimpleProd (G × H) := by
  have : Finite G := hG.finite
  have : Finite H := hH.finite
  let _ := boolProdGroup (Shrink.{max u v} G) (Shrink.{max u v} H)
  let eG : G ≃* Shrink.{max u v} G := (Shrink.mulEquiv : Shrink.{max u v} G ≃* G).symm
  let eH : H ≃* Shrink.{max u v} H := (Shrink.mulEquiv : Shrink.{max u v} H ≃* H).symm
  have hF : ∀ b : Bool, Group.IsNonabelianSimpleProd
      (boolProdType (Shrink.{max u v} G) (Shrink.{max u v} H) b)
    | true => hG.of_mulEquiv eG
    | false => hH.of_mulEquiv eH
  let e : (G × H) ≃* (∀ b : Bool, boolProdType (Shrink.{max u v} G) (Shrink.{max u v} H) b) :=
    { toFun := fun p b ↦ match b with
        | true => eG p.1
        | false => eH p.2
      invFun := fun f ↦ (eG.symm (f true), eH.symm (f false))
      left_inv := fun p ↦ Prod.ext (eG.symm_apply_apply p.1) (eH.symm_apply_apply p.2)
      right_inv := fun f ↦ funext fun b ↦ match b with
        | true => eG.apply_symm_apply (f true)
        | false => eH.apply_symm_apply (f false)
      map_mul' := fun p q ↦ funext fun b ↦ match b with
        | true => map_mul eG p.1 q.1
        | false => map_mul eH p.2 q.2 }
  exact (Group.IsNonabelianSimpleProd.pi hF).of_mulEquiv e.symm

end NonabelianSimpleProd

/-! ### Normal subgroups, quotients, complements, and socles -/

section NormalSubgroupStructure

/-- If a normal subgroup $N$ of a product $\prod_{i=0}^{k-1} S_i$ of nonabelian simple groups
contains an element $f$ with $f(i) \neq 1$, then $N$ contains the entire $i$-th factor. -/
theorem Pi.range_mulSingle_le_of_normal_of_apply_ne_one {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    {N : _root_.Subgroup (∀ i, S i)} [N.Normal] {f : ∀ i, S i} (hf : f ∈ N)
    {i : Fin k} (hi : f i ≠ 1) : (MonoidHom.mulSingle S i).range ≤ N := by
  classical
  have hnotZ : f i ∉ _root_.Subgroup.center (S i) := by
    rw [_root_.Group.IsNonabelianSimple.center_eq_bot, _root_.Subgroup.mem_bot]; exact hi
  rw [_root_.Subgroup.mem_center_iff] at hnotZ; push Not at hnotZ
  obtain ⟨s, hs⟩ := hnotZ
  have hcomm_ne : ⁅f i, s⁆ ≠ 1 := by
    rw [ne_eq, commutatorElement_eq_one_iff_mul_comm]; exact hs.symm
  let c : ∀ j, S j := ⁅f, MonoidHom.mulSingle S i s⁆
  have hcN : c ∈ N := by
    dsimp only [c]
    rw [commutatorElement_def, mul_assoc f, mul_assoc f]
    have hnorm : N.Normal := inferInstance
    exact N.mul_mem hf (hnorm.conj_mem f⁻¹ (N.inv_mem hf) _)
  have hc_eq : c = MonoidHom.mulSingle S i ⁅f i, s⁆ := by
    ext j; by_cases hj : j = i
    · subst hj; simp [c, commutatorElement_def]
    · simp [c, commutatorElement_def, hj]
  rw [hc_eq] at hcN
  let K : _root_.Subgroup (S i) := N.comap (MonoidHom.mulSingle S i)
  have hKne : K ≠ ⊥ := fun hbot ↦
    hcomm_ne (_root_.Subgroup.mem_bot.mp (hbot ▸ (hcN : ⁅f i, s⁆ ∈ K)))
  have hKtop : K = ⊤ := (_root_.Subgroup.Normal.eq_bot_or_eq_top K).resolve_left hKne
  rintro _ ⟨t, rfl⟩
  change t ∈ K
  rw [hKtop]
  exact _root_.Subgroup.mem_top t

/-- Membership in a normal subgroup $N \trianglelefteq \prod_{i=0}^{k-1} S_i$ of nonabelian
simple groups holds iff every nontrivial coordinate of $f$ has its entire factor inside $N$. -/
theorem Pi.mem_normal_iff_forall_ne_one {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (N : _root_.Subgroup (∀ i, S i)) [N.Normal] (f : ∀ i, S i) :
    f ∈ N ↔ ∀ i, f i ≠ 1 → (MonoidHom.mulSingle S i).range ≤ N := by
  refine ⟨fun hf i hi ↦ Pi.range_mulSingle_le_of_normal_of_apply_ne_one hf hi, fun hall ↦ ?_⟩
  classical
  let trunc : ℕ → ∀ i : Fin k, S i := fun m i ↦ if (i : ℕ) < m then f i else 1
  have hmem : ∀ m : ℕ, trunc m ∈ N := by
    intro m; induction m with
    | zero =>
      have h1 : trunc 0 = 1 := funext fun i ↦ by simp [trunc]
      exact h1 ▸ N.one_mem
    | succ m ih =>
      by_cases hm : m < k
      · let i₀ : Fin k := ⟨m, hm⟩
        have hstep : trunc (m + 1) = trunc m * MonoidHom.mulSingle S i₀ (f i₀) := by
          ext j; by_cases hj : j = i₀
          · subst hj; simp [trunc, i₀]
          · have hne : (j : ℕ) ≠ m := fun heq ↦ hj (Fin.ext heq)
            simp [trunc, hj, show (j : ℕ) < m + 1 ↔ (j : ℕ) < m by omega]
        have hsN : MonoidHom.mulSingle S i₀ (f i₀) ∈ N := by
          by_cases hf0 : f i₀ = 1
          · simp [hf0, N.one_mem]
          · exact hall i₀ hf0 ⟨f i₀, rfl⟩
        exact hstep ▸ N.mul_mem ih hsN
      · have heq : trunc (m + 1) = trunc m := funext fun j ↦ by
          have hjk : (j : ℕ) < k := j.isLt
          simp [trunc, show (j : ℕ) < m + 1 ↔ (j : ℕ) < m by omega]
        exact heq ▸ ih
  have hfull : trunc k = f := funext fun i ↦ by simp [trunc, i.isLt]
  exact hfull ▸ hmem k

/-- Every normal subgroup $N \trianglelefteq \prod_{i=0}^{k-1} S_i$ of nonabelian simple groups
equals $\{f \mid \forall i,\, f(i) \neq 1 \implies \mathrm{range}(\mathrm{mulSingle}_i) \le N\}$.
-/
theorem Pi.normal_eq_setOf_isNonabelianSimple {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (N : _root_.Subgroup (∀ i, S i)) [N.Normal] :
    (N : Set (∀ i, S i)) = {f | ∀ i, f i ≠ 1 → (MonoidHom.mulSingle S i).range ≤ N} :=
  Set.ext fun f ↦ Pi.mem_normal_iff_forall_ne_one N f

/-- In $\prod_{i=0}^{k-1} S_i$ with each $S_i$ nonabelian simple, an element $f$ centralizes a
normal subgroup $N$ iff $f(i) = 1$ at every coordinate $i$ whose factor lies in $N$. -/
theorem Pi.mem_centralizer_normal_iff {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (N : _root_.Subgroup (∀ i, S i)) [N.Normal] (f : ∀ i, S i) :
    f ∈ _root_.Subgroup.centralizer (N : Set (∀ i, S i)) ↔
      ∀ i, (MonoidHom.mulSingle S i).range ≤ N → f i = 1 := by
  classical
  refine ⟨fun hf i hi ↦ ?_, fun hf ↦ ?_⟩
  · have hZ : f i ∈ _root_.Subgroup.center (S i) := _root_.Subgroup.mem_center_iff.mpr fun s ↦ by
      have hc :=
        _root_.Subgroup.mem_centralizer_iff.mp hf (MonoidHom.mulSingle S i s) (hi ⟨s, rfl⟩)
      simpa using congrFun hc i
    rwa [_root_.Group.IsNonabelianSimple.center_eq_bot, _root_.Subgroup.mem_bot] at hZ
  · refine _root_.Subgroup.mem_centralizer_iff.mpr fun n hn ↦ funext fun i ↦ ?_
    by_cases hni : n i = 1
    · simp [hni]
    · have hfi : f i = 1 := hf i (Pi.range_mulSingle_le_of_normal_of_apply_ne_one hn hni)
      simp [hfi]

/-- Every quotient of a `PaperLib.Group.IsNonabelianSimpleProd` group by a normal subgroup again
satisfies `PaperLib.Group.IsNonabelianSimpleProd`. -/
theorem Group.IsNonabelianSimpleProd.quotient {G : Type u} [Group G]
    (hG : Group.IsNonabelianSimpleProd G) (N : _root_.Subgroup G) [N.Normal] :
    Group.IsNonabelianSimpleProd (G ⧸ N) := by
  classical
  obtain ⟨k, S, _, hS, ⟨e⟩⟩ := hG
  have (i : Fin k) : Finite (S i) := (hS i).1
  have (i : Fin k) : _root_.Group.IsNonabelianSimple (S i) := (hS i).2
  let N' : _root_.Subgroup (∀ i, S i) := N.map e.toMonoidHom
  have hN'_norm : N'.Normal := e.normal_map_iff.mpr ‹_›
  let J := {i : Fin k // ¬ (MonoidHom.mulSingle S i).range ≤ N'}
  let m := Nat.card J
  let eJ : Fin m ≃ J := (Finite.equivFin J).symm
  let φ : (∀ i, S i) →* (∀ r : Fin m, S (eJ r).1) :=
    { toFun := fun f r ↦ f (eJ r).1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hφ_surj : Function.Surjective φ := fun g ↦ by
    refine ⟨fun i ↦ if hi : ¬ (MonoidHom.mulSingle S i).range ≤ N'
      then cast (congrArg (fun j : J ↦ S j.1) (eJ.apply_symm_apply ⟨i, hi⟩))
        (g (eJ.symm ⟨i, hi⟩))
      else 1, funext fun r ↦ ?_⟩
    dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs with h
    · exact absurd h (eJ r).2
    · rw [cast_eq_iff_heq]
      have h1 : (⟨(eJ r).1, h⟩ : J) = eJ r := Subtype.ext rfl
      have h2 : eJ.symm ⟨(eJ r).1, h⟩ = r := by rw [h1, eJ.symm_apply_apply]
      rw [h2]
  have hφ_ker : φ.ker = N' := by
    ext f
    rw [MonoidHom.mem_ker, Pi.mem_normal_iff_forall_ne_one]
    refine ⟨fun hf i hi ↦ by_contra fun hnot ↦ hi ?_, fun hf ↦ funext fun r ↦ ?_⟩
    · have h0 := congrFun hf (eJ.symm ⟨i, hnot⟩)
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, _root_.Pi.one_apply] at h0
      have heq : (eJ (eJ.symm ⟨i, hnot⟩)).1 = i := congrArg Subtype.val (eJ.apply_symm_apply _)
      rwa [← heq]
    · by_contra hne
      exact (eJ r).2 (hf (eJ r).1 hne)
  let eq1 : (G ⧸ N) ≃* ((∀ i, S i) ⧸ N') := QuotientGroup.congr N N' e rfl
  let eq2 : ((∀ i, S i) ⧸ N') ≃* (∀ r : Fin m, S (eJ r).1) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  exact ⟨m, fun r ↦ S (eJ r).1, inferInstance, fun r ↦ hS (eJ r).1, ⟨eq1.trans eq2⟩⟩

private theorem pi_inf_centralizer_eq_bot {k : ℕ} {S : Fin k → Type u} [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] (N : _root_.Subgroup (∀ i, S i)) [N.Normal] :
    N ⊓ _root_.Subgroup.centralizer (N : Set (∀ i, S i)) = ⊥ := by
  classical
  rw [eq_bot_iff]; intro f ⟨hfN, hfC⟩
  rw [_root_.Subgroup.mem_bot]; ext i
  by_cases hi : (MonoidHom.mulSingle S i).range ≤ N
  · exact (Pi.mem_centralizer_normal_iff N f).mp hfC i hi
  · by_contra hne
    exact hi ((Pi.mem_normal_iff_forall_ne_one N f).mp hfN i hne)

private theorem pi_sup_centralizer_eq_top {k : ℕ} {S : Fin k → Type u} [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] (N : _root_.Subgroup (∀ i, S i)) [N.Normal] :
    N ⊔ _root_.Subgroup.centralizer (N : Set (∀ i, S i)) = ⊤ := by
  classical
  rw [eq_top_iff]; intro g _
  let g₁ : ∀ i, S i := fun i ↦ if (MonoidHom.mulSingle S i).range ≤ N then g i else 1
  let g₂ : ∀ i, S i := fun i ↦ if (MonoidHom.mulSingle S i).range ≤ N then 1 else g i
  have hg₁ : g₁ ∈ N := (Pi.mem_normal_iff_forall_ne_one N g₁).mpr fun i hi ↦ by
    dsimp only [g₁] at hi
    split_ifs at hi with h
    · exact h
    · exact (hi rfl).elim
  have hg₂ : g₂ ∈ _root_.Subgroup.centralizer (N : Set (∀ i, S i)) :=
    (Pi.mem_centralizer_normal_iff N g₂).mpr fun i hi ↦ by dsimp only [g₂]; simp [hi]
  have hmul : g₁ * g₂ = g := funext fun i ↦ by
    simp only [_root_.Pi.mul_apply, g₁, g₂]; split_ifs <;> simp
  exact hmul ▸ _root_.Subgroup.mul_mem_sup hg₁ hg₂

private theorem map_centralizer {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (N : _root_.Subgroup G₁) :
    (_root_.Subgroup.centralizer (N : Set G₁)).map e.toMonoidHom =
      _root_.Subgroup.centralizer (N.map e.toMonoidHom : Set G₂) := by
  ext y
  rw [_root_.Subgroup.mem_map, _root_.Subgroup.mem_centralizer_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, _root_.Subgroup.mem_centralizer_iff.mpr fun x hx ↦
    e.injective ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨c, hc, rfl⟩ _ ⟨n, hn, rfl⟩
    rw [← map_mul, ← map_mul, _root_.Subgroup.mem_centralizer_iff.mp hc n hn]
  · simpa using hy (e x) (_root_.Subgroup.mem_map_of_mem _ hx)

/-- In a `PaperLib.Group.IsNonabelianSimpleProd` group $G$, any normal subgroup
$N \trianglelefteq G$ intersects its centralizer trivially: $N \sqcap C_G(N) = \bot$. -/
theorem Group.IsNonabelianSimpleProd.inf_centralizer_eq_bot {G : Type u} [Group G]
    (hG : Group.IsNonabelianSimpleProd G) (N : _root_.Subgroup G) [N.Normal] :
    N ⊓ _root_.Subgroup.centralizer (N : Set G) = ⊥ := by
  obtain ⟨k, S, _, hS, ⟨e⟩⟩ := hG
  have (i : Fin k) : _root_.Group.IsNonabelianSimple (S i) := (hS i).2
  let N' := N.map e.toMonoidHom
  have hN'_norm : N'.Normal := e.normal_map_iff.mpr ‹_›
  have hmap : (N ⊓ _root_.Subgroup.centralizer (N : Set G)).map e.toMonoidHom = ⊥ := by
    rw [_root_.Subgroup.map_inf _ _ e.toMonoidHom e.injective, map_centralizer]
    exact pi_inf_centralizer_eq_bot N'
  exact (_root_.Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp hmap

/-- In a `PaperLib.Group.IsNonabelianSimpleProd` group $G$, any normal subgroup
$N \trianglelefteq G$ joins with its centralizer to the whole group: $N \sqcup C_G(N) = \top$. -/
theorem Group.IsNonabelianSimpleProd.sup_centralizer_eq_top {G : Type u} [Group G]
    (hG : Group.IsNonabelianSimpleProd G) (N : _root_.Subgroup G) [N.Normal] :
    N ⊔ _root_.Subgroup.centralizer (N : Set G) = ⊤ := by
  obtain ⟨k, S, _, hS, ⟨e⟩⟩ := hG
  have (i : Fin k) : _root_.Group.IsNonabelianSimple (S i) := (hS i).2
  let N' := N.map e.toMonoidHom
  have hN'_norm : N'.Normal := e.normal_map_iff.mpr ‹_›
  have hmap : (N ⊔ _root_.Subgroup.centralizer (N : Set G)).map e.toMonoidHom = ⊤ := by
    rw [_root_.Subgroup.map_sup, map_centralizer]
    exact pi_sup_centralizer_eq_top N'
  have htop : (⊤ : _root_.Subgroup G).map e.toMonoidHom = ⊤ :=
    _root_.Subgroup.map_top_of_surjective _ e.surjective
  exact _root_.Subgroup.map_injective e.injective (hmap.trans htop.symm)

/-- Every normal subgroup $N \trianglelefteq G$ of a `PaperLib.Group.IsNonabelianSimpleProd` group
$G$ admits a normal complement $M = C_G(N) \trianglelefteq G$ with $N \sqcap M = \bot$ and
$N \sqcup M = \top$. -/
theorem Group.IsNonabelianSimpleProd.exists_isComplement_of_normal {G : Type u} [Group G]
    (hG : Group.IsNonabelianSimpleProd G) (N : _root_.Subgroup G) [N.Normal] :
    ∃ M : _root_.Subgroup G, M.Normal ∧ N ⊓ M = ⊥ ∧ N ⊔ M = ⊤ :=
  ⟨_root_.Subgroup.centralizer (N : Set G), inferInstance,
    hG.inf_centralizer_eq_bot N, hG.sup_centralizer_eq_top N⟩

/-- In a finite group $K$ with trivial solvable radical $R(K) = \bot$, the socle $\mathrm{Soc}(K)$
is a finite direct product of finite nonabelian simple groups. -/
theorem Subgroup.isNonabelianSimpleProd_socle_of_solvableRadical_eq_bot {K : Type u} [Group K]
    [Finite K] (hR : _root_.Subgroup.solvableRadical K = ⊥) :
    Group.IsNonabelianSimpleProd (_root_.Subgroup.socle K) := by
  classical
  have hNotComm : ∀ M : _root_.Subgroup K,
      PaperLib.Subgroup.IsMinimalNormal M → ¬ IsMulCommutative M := by
    intro M hM hcomm
    have := hM.normal
    have : _root_.Group.IsSolvable M := _root_.Group.isSolvable_of_comm mul_comm'
    have hle : M ≤ _root_.Subgroup.solvableRadical K :=
      _root_.Subgroup.le_solvableRadical_of_normal_of_isSolvable
    rw [hR, le_bot_iff] at hle
    exact hM.ne_bot hle
  have hmin : ∀ M : _root_.Subgroup K,
      PaperLib.Subgroup.IsMinimalNormal M → Group.IsNonabelianSimpleProd M := by
    intro M hM
    obtain ⟨s, T, _, hSimp, ⟨eM⟩⟩ :=
      _root_.Subgroup.exists_isNonabelianSimple_finPi_of_isMinimalNormal hM (hNotComm M hM)
    exact ⟨s, fun _ ↦ T, inferInstance, fun _ ↦ ⟨inferInstance, hSimp⟩, ⟨eM⟩⟩
  have hfinset : ∀ s : Finset (_root_.Subgroup K),
      (∀ M ∈ s, PaperLib.Subgroup.IsMinimalNormal M) →
      Group.IsNonabelianSimpleProd ↥(⨆ M ∈ s, M) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro _
      have heq : (⨆ M ∈ (∅ : Finset (_root_.Subgroup K)), M) = ⊥ := by simp
      let _ : Subsingleton ↥(⨆ M ∈ (∅ : Finset (_root_.Subgroup K)), M) := heq ▸ inferInstance
      exact Group.IsNonabelianSimpleProd.of_subsingleton
    | insert M s hMns ih =>
      intro hs
      have hM : PaperLib.Subgroup.IsMinimalNormal M := hs M (Finset.mem_insert_self M s)
      have hs' : ∀ N ∈ s, PaperLib.Subgroup.IsMinimalNormal N :=
        fun N hNs ↦ hs N (Finset.mem_insert_of_mem hNs)
      let H : _root_.Subgroup K := ⨆ N ∈ s, N
      have hM_norm : M.Normal := hM.normal
      have hH_norm : H.Normal :=
        _root_.Subgroup.biSup_normal _ _ fun N hNs ↦ (hs' N hNs).normal
      have hHC : H ≤ _root_.Subgroup.centralizer (M : Set K) := iSup₂_le fun N hNs ↦
        hM.le_centralizer_of_ne (hs' N hNs) (ne_of_mem_of_not_mem hNs hMns).symm
      have hZM : _root_.Subgroup.center M = ⊥ :=
        (hM.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left (hNotComm M hM)).2
      have hinf : M ⊓ H = ⊥ := by
        rw [eq_bot_iff]; intro x ⟨hxM, hxH⟩; rw [_root_.Subgroup.mem_bot]
        have hxZ : (⟨x, hxM⟩ : M) ∈ _root_.Subgroup.center M :=
          _root_.Subgroup.mem_center_iff.mpr fun m ↦
            Subtype.ext (_root_.Subgroup.mem_centralizer_iff.mp (hHC hxH) m.1 m.2)
        rw [hZM, _root_.Subgroup.mem_bot] at hxZ
        exact congrArg Subtype.val hxZ
      have heq : (⨆ N ∈ insert M s, N) = M ⊔ H := by rw [Finset.iSup_insert]
      exact ((hmin M hM).prod (ih hs')).of_mulEquiv
        ((_root_.Subgroup.prodMulEquivSupOfNormal hinf).trans
          (_root_.MulEquiv.subgroupCongr heq.symm))
  let S : Set (_root_.Subgroup K) := {M : _root_.Subgroup K | PaperLib.Subgroup.IsMinimalNormal M}
  have hfin : S.Finite := Set.toFinite S
  have hsoc : _root_.Subgroup.socle K = ⨆ M ∈ hfin.toFinset, M := by
    rw [_root_.Subgroup.socle_def K, sSup_eq_iSup]
    simp only [Set.Finite.mem_toFinset]
    rfl
  exact (hfinset hfin.toFinset fun M hM ↦ hfin.mem_toFinset.mp hM).of_mulEquiv
    (_root_.MulEquiv.subgroupCongr hsoc.symm)

end NormalSubgroupStructure

/-! ### Alternating insoluble series and insoluble length -/

section InsolubleLength

/-- A normal series $1 = S_0 \le S_1 \le \cdots \le S_{2h+1} = K$ of length $2h+1$ is an
*alternating insoluble series* of insoluble length parameter $h$ if $S_{i+1}/S_i$ is solvable for
even $i$ and a finite direct product of finite nonabelian simple groups for odd $i$. -/
@[expose]
def Group.IsAlternatingInsolubleSeries {K : Type*} [Group K] (h : ℕ)
    (S : Fin (2 * h + 2) → _root_.Subgroup K) : Prop :=
  S 0 = ⊥ ∧ S ⟨2 * h + 1, by omega⟩ = ⊤ ∧ Monotone S ∧ (∀ i, (S i).Normal) ∧
    ∀ (i : Fin (2 * h + 1)) [(S i.castSucc).Normal],
      if Even (i : ℕ) then
        _root_.Group.IsSolvable (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))
      else Group.IsNonabelianSimpleProd (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/-- Definitional equality unfolding `PaperLib.Group.IsAlternatingInsolubleSeries`. -/
theorem Group.isAlternatingInsolubleSeries_def {K : Type*} [Group K] (h : ℕ)
    (S : Fin (2 * h + 2) → _root_.Subgroup K) :
    Group.IsAlternatingInsolubleSeries h S =
      (S 0 = ⊥ ∧ S ⟨2 * h + 1, by omega⟩ = ⊤ ∧ Monotone S ∧ (∀ i, (S i).Normal) ∧
        ∀ (i : Fin (2 * h + 1)) [(S i.castSucc).Normal],
          if Even (i : ℕ) then
            _root_.Group.IsSolvable (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))
          else Group.IsNonabelianSimpleProd
            (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))) := rfl

/-- Characterization of `PaperLib.Group.IsAlternatingInsolubleSeries`. -/
@[grind =]
theorem Group.isAlternatingInsolubleSeries_iff {K : Type*} [Group K] {h : ℕ}
    {S : Fin (2 * h + 2) → _root_.Subgroup K} :
    Group.IsAlternatingInsolubleSeries h S ↔
      S 0 = ⊥ ∧ S ⟨2 * h + 1, by omega⟩ = ⊤ ∧ Monotone S ∧ (∀ i, (S i).Normal) ∧
        ∀ (i : Fin (2 * h + 1)) [(S i.castSucc).Normal],
          if Even (i : ℕ) then
            _root_.Group.IsSolvable (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))
          else Group.IsNonabelianSimpleProd
            (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) :=
  Iff.rfl

namespace Group.IsAlternatingInsolubleSeries

section Projections

variable {K : Type*} [Group K] {h : ℕ} {S : Fin (2 * h + 2) → _root_.Subgroup K}

/-- The initial term of an alternating insoluble series is `⊥`. -/
theorem apply_zero (hS : Group.IsAlternatingInsolubleSeries h S) : S 0 = ⊥ := hS.1

/-- The terminal term of an alternating insoluble series is `⊤`. -/
theorem apply_last (hS : Group.IsAlternatingInsolubleSeries h S) :
    S ⟨2 * h + 1, by omega⟩ = ⊤ := hS.2.1

/-- An alternating insoluble series is monotone. -/
theorem monotone (hS : Group.IsAlternatingInsolubleSeries h S) : Monotone S := hS.2.2.1

/-- Every term of an alternating insoluble series is normal in $K$. -/
theorem normal (hS : Group.IsAlternatingInsolubleSeries h S) (i : Fin (2 * h + 2)) :
    (S i).Normal := hS.2.2.2.1 i

/-- Every even-indexed quotient $S_{i+1} / S_i$ of an alternating insoluble series is solvable. -/
theorem isSolvable_factor (hS : Group.IsAlternatingInsolubleSeries h S) (i : Fin (2 * h + 1))
    (hi : Even (i : ℕ)) :
    have := hS.normal i.castSucc
    _root_.Group.IsSolvable (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) := by
  have := hS.normal i.castSucc
  simpa only [hi, ↓reduceIte] using hS.2.2.2.2 i

/-- Every odd-indexed quotient $S_{i+1} / S_i$ of an alternating insoluble series satisfies
`PaperLib.Group.IsNonabelianSimpleProd`. -/
theorem isNonabelianSimpleProd_factor (hS : Group.IsAlternatingInsolubleSeries h S)
    (i : Fin (2 * h + 1)) (hi : ¬ Even (i : ℕ)) :
    have := hS.normal i.castSucc
    Group.IsNonabelianSimpleProd (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) := by
  have := hS.normal i.castSucc
  simpa only [hi, ↓reduceIte] using hS.2.2.2.2 i

end Projections

private lemma map_subgroupOf_eq {K : Type u} {L : Type v} [Group K] [Group L]
    (e : K ≃* L) (A B : _root_.Subgroup K) :
    (A.subgroupOf B).map (e.subgroupMap B).toMonoidHom =
      (A.map e.toMonoidHom).subgroupOf (B.map e.toMonoidHom) := by
  ext ⟨y, hy⟩
  simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_subgroupOf,
    _root_.MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨⟨x, hxB⟩, hxA, hxy⟩
    have hxe : e x = y := congrArg Subtype.val hxy
    exact ⟨x, hxA, hxe⟩
  · rintro ⟨x, hxA, hxe⟩
    obtain ⟨a, haB, hay⟩ := hy
    have hax : a = x := e.injective (hay.trans hxe.symm)
    exact ⟨⟨x, hax ▸ haB⟩, hxA, Subtype.ext hxe⟩

/-- Mapping an alternating insoluble series along a group isomorphism yields an alternating
insoluble series of the same parameter $h$. -/
theorem map_mulEquiv {K : Type u} {L : Type v} [Group K] [Group L] {h : ℕ}
    {S : Fin (2 * h + 2) → _root_.Subgroup K} (hS : Group.IsAlternatingInsolubleSeries h S)
    (e : K ≃* L) :
    Group.IsAlternatingInsolubleSeries h (fun i ↦ (S i).map e.toMonoidHom) := by
  refine ⟨by dsimp only; rw [hS.apply_zero, _root_.Subgroup.map_bot],
    by dsimp only; rw [hS.apply_last, _root_.Subgroup.map_top_of_surjective _ e.surjective],
    fun _ _ hij ↦ _root_.Subgroup.map_mono (hS.monotone hij),
    fun i ↦ e.normal_map_iff.mpr (hS.normal i), fun i _ ↦ ?_⟩
  let _ : (S i.castSucc).Normal := hS.normal i.castSucc
  let _ : ((S i.castSucc).map e.toMonoidHom).Normal := e.normal_map_iff.mpr ‹_›
  let eFac : (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) ≃*
      (↥((S i.succ).map e.toMonoidHom) ⧸
        ((S i.castSucc).map e.toMonoidHom).subgroupOf ((S i.succ).map e.toMonoidHom)) :=
    QuotientGroup.congr _ _ (e.subgroupMap (S i.succ)) (map_subgroupOf_eq e _ _)
  split_ifs with hev
  · exact eFac.isSolvable_congr.mp (hS.isSolvable_factor i hev)
  · exact (hS.isNonabelianSimpleProd_factor i hev).of_mulEquiv eFac

/-- Mapping an alternating insoluble series along a surjective homomorphism produces an alternating
insoluble series of the same parameter $h$. -/
theorem map_of_surjective {K : Type u} {L : Type v} [Group K] [Group L] {h : ℕ}
    {S : Fin (2 * h + 2) → _root_.Subgroup K} (hS : Group.IsAlternatingInsolubleSeries h S)
    (φ : K →* L) (hφ : Function.Surjective φ) :
    Group.IsAlternatingInsolubleSeries h (fun i ↦ (S i).map φ) := by
  refine ⟨by dsimp only; rw [hS.apply_zero, _root_.Subgroup.map_bot],
    by dsimp only; rw [hS.apply_last, _root_.Subgroup.map_top_of_surjective φ hφ],
    fun _ _ hij ↦ _root_.Subgroup.map_mono (hS.monotone hij),
    fun i ↦ (hS.normal i).map φ hφ, fun i _ ↦ ?_⟩
  let _ : (S i.castSucc).Normal := hS.normal i.castSucc
  let T := fun j ↦ (S j).map φ
  let _ : (T i.castSucc).Normal := (hS.normal i.castSucc).map φ hφ
  let φSub : ↥(S i.succ) →* ↥(T i.succ) :=
    (φ.comp (S i.succ).subtype).codRestrict (T i.succ) fun x ↦ _root_.Subgroup.mem_map_of_mem φ x.2
  have hφSub_surj : Function.Surjective φSub := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := _root_.Subgroup.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  let ψ : ↥(S i.succ) →* ↥(T i.succ) ⧸ (T i.castSucc).subgroupOf (T i.succ) :=
    (QuotientGroup.mk' ((T i.castSucc).subgroupOf (T i.succ))).comp φSub
  have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hφSub_surj
  have hker : (S i.castSucc).subgroupOf (S i.succ) ≤ ψ.ker := by
    rintro ⟨x, hx⟩ hxmem
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, _root_.Subgroup.mem_subgroupOf]
    exact _root_.Subgroup.mem_map_of_mem φ (_root_.Subgroup.mem_subgroupOf.mp hxmem)
  let ψbar : (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) →*
      (↥(T i.succ) ⧸ (T i.castSucc).subgroupOf (T i.succ)) :=
    QuotientGroup.lift _ ψ hker
  have hψbar_surj : Function.Surjective ψbar := fun q ↦ by
    obtain ⟨x, hx⟩ := hψ_surj q
    exact ⟨QuotientGroup.mk x, hx⟩
  split_ifs with hev
  · have := hS.isSolvable_factor i hev
    exact _root_.Group.isSolvable_of_surjective hψbar_surj
  · have hQ := (hS.isNonabelianSimpleProd_factor i hev).quotient ψbar.ker
    exact hQ.of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective ψbar hψbar_surj)

/-- Padding an alternating insoluble series by trailing `⊤` terms yields an alternating insoluble
series for any larger length parameter $h \ge h_0$. -/
theorem pad {K : Type*} [Group K] {h₀ h : ℕ} {S : Fin (2 * h₀ + 2) → _root_.Subgroup K}
    (hS : Group.IsAlternatingInsolubleSeries h₀ S) (hle : h₀ ≤ h) :
    ∃ S' : Fin (2 * h + 2) → _root_.Subgroup K, Group.IsAlternatingInsolubleSeries h S' := by
  let S' : Fin (2 * h + 2) → _root_.Subgroup K := fun i ↦
    if hi : (i : ℕ) < 2 * h₀ + 2 then S ⟨i, hi⟩ else ⊤
  refine ⟨S', ?_, ?_, ?_, ?_, fun i _ ↦ ?_⟩
  · simp [S', hS.apply_zero]
  · by_cases hlt : 2 * h + 1 < 2 * h₀ + 2
    · have heq : h = h₀ := by omega
      subst heq; simp [S', hS.apply_last]
    · simp [S', hlt]
  · intro i j hij
    dsimp only [S']
    split_ifs with hi hj hj
    · exact hS.monotone hij
    · exact le_top
    · exfalso; have : (i : ℕ) ≤ (j : ℕ) := hij; omega
    · exact le_rfl
  · intro i; dsimp only [S']; split_ifs with hi
    · exact hS.normal ⟨i, hi⟩
    · exact _root_.Subgroup.normal_top
  · by_cases hi : (i : ℕ) < 2 * h₀ + 1
    · have hi1 : (i : ℕ) < 2 * h₀ + 2 := by omega
      have hi2 : (i : ℕ) + 1 < 2 * h₀ + 2 := by omega
      let i₀ : Fin (2 * h₀ + 1) := ⟨i, hi⟩
      have hS_cs : S' i.castSucc = S i₀.castSucc := by
        simp only [S', Fin.val_castSucc, hi1, ↓reduceDIte]; rfl
      have hS_sc : S' i.succ = S i₀.succ := by
        simp only [S', Fin.val_succ, hi2, ↓reduceDIte]; rfl
      let _ : (S i₀.castSucc).Normal := hS.normal i₀.castSucc
      let _ : (S' i.castSucc).Normal := hS_cs ▸ inferInstance
      let e₁ : ↥(S' i.succ) ≃* ↥(S i₀.succ) := _root_.MulEquiv.subgroupCongr hS_sc
      have hmap : ((S' i.castSucc).subgroupOf (S' i.succ)).map e₁.toMonoidHom =
          (S i₀.castSucc).subgroupOf (S i₀.succ) := by
        ext ⟨x, hx⟩
        simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_subgroupOf,
          _root_.MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨⟨y, hy_sc⟩, hy_cs, hxy⟩
          have heq : y = x := congrArg Subtype.val hxy
          exact heq ▸ (hS_cs ▸ hy_cs)
        · intro hxc
          exact ⟨⟨x, hS_sc.symm ▸ hx⟩, hS_cs.symm ▸ hxc, rfl⟩
      let eFac : (↥(S' i.succ) ⧸ (S' i.castSucc).subgroupOf (S' i.succ)) ≃*
          (↥(S i₀.succ) ⧸ (S i₀.castSucc).subgroupOf (S i₀.succ)) :=
        QuotientGroup.congr _ _ e₁ hmap
      split_ifs with hev
      · exact (eFac.isSolvable_congr).mpr (hS.isSolvable_factor i₀ hev)
      · exact (hS.isNonabelianSimpleProd_factor i₀ hev).of_mulEquiv eFac.symm
    · have hS_cs : S' i.castSucc = ⊤ := by
        dsimp only [S']; split_ifs with h1
        · simp only [Fin.val_castSucc] at h1
          have heq : (i : ℕ) = 2 * h₀ + 1 := by omega
          simpa only [Fin.ext_iff, Fin.val_castSucc, heq] using hS.apply_last
        · rfl
      have hS_sc : S' i.succ = ⊤ := by
        dsimp only [S']; split_ifs with h2
        · exfalso; simp only [Fin.val_succ] at h2; omega
        · rfl
      have hsub : Subsingleton (↥(S' i.succ) ⧸ (S' i.castSucc).subgroupOf (S' i.succ)) := by
        have htop : (S' i.castSucc).subgroupOf (S' i.succ) = ⊤ := by
          rw [hS_cs, hS_sc, _root_.Subgroup.top_subgroupOf]
        rw [htop]; exact QuotientGroup.subsingleton_quotient_top
      split_ifs
      · infer_instance
      · exact Group.IsNonabelianSimpleProd.of_subsingleton

end Group.IsAlternatingInsolubleSeries

/-- Group isomorphisms preserve alternating insoluble series in both directions. -/
theorem MulEquiv.isAlternatingInsolubleSeries_map_iff {K : Type u} {L : Type v}
    [Group K] [Group L] (e : K ≃* L) {h : ℕ} {S : Fin (2 * h + 2) → _root_.Subgroup K} :
    Group.IsAlternatingInsolubleSeries h (fun i ↦ (S i).map e.toMonoidHom) ↔
      Group.IsAlternatingInsolubleSeries h S := by
  refine ⟨fun hT ↦ ?_, fun hS ↦ hS.map_mulEquiv e⟩
  have hS' := hT.map_mulEquiv e.symm
  have heq : (fun i ↦ ((S i).map e.toMonoidHom).map e.symm.toMonoidHom) = S :=
    funext fun i ↦ by ext x; simp
  rwa [heq] at hS'

private lemma exists_series_of_isSolvable {K : Type*} [Group K] [_root_.Group.IsSolvable K] :
    ∃ S : Fin 2 → _root_.Subgroup K, Group.IsAlternatingInsolubleSeries 0 S := by
  let S : Fin 2 → _root_.Subgroup K := ![⊥, ⊤]
  refine ⟨S, rfl, rfl, fun i j hij ↦ ?_, fun i ↦ ?_, fun i _ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [S]
  · fin_cases i <;> [exact _root_.Subgroup.normal_bot; exact _root_.Subgroup.normal_top]
  · fin_cases i
    let _ : (S 0).Normal := _root_.Subgroup.normal_bot
    have hsolv : _root_.Group.IsSolvable (↥(S 1) ⧸ (S 0).subgroupOf (S 1)) := by
      have heq : S 0 = ⊥ := rfl
      have htop : S 1 = ⊤ := rfl
      have e : (↥(S 1) ⧸ (S 0).subgroupOf (S 1)) ≃* K :=
        (QuotientGroup.quotientMulEquivOfEq (by simp [heq])).trans
          (QuotientGroup.quotientBot.trans (_root_.MulEquiv.subgroupCongr htop |>.trans
            _root_.Subgroup.topEquiv))
      exact e.isSolvable_congr.mpr inferInstance
    split_ifs with hev
    · exact hsolv
    · exact absurd (by decide : Even ((0 : Fin 1) : ℕ)) hev

private lemma splice_alternatingInsolubleSeries {G : Type u} [Group G]
    (S₁ S₂ : _root_.Subgroup G) [S₁.Normal] [S₂.Normal] [_root_.Group.IsSolvable S₁]
    (hS₁₂ : S₁ ≤ S₂)
    (h21 : Group.IsNonabelianSimpleProd (↥S₂ ⧸ S₁.subgroupOf S₂))
    {h' : ℕ} {T : Fin (2 * h' + 2) → _root_.Subgroup (G ⧸ S₂)}
    (hT : Group.IsAlternatingInsolubleSeries h' T) :
    ∃ S : Fin (2 * (h' + 1) + 2) → _root_.Subgroup G,
      Group.IsAlternatingInsolubleSeries (h' + 1) S := by
  let π₂ : G →* G ⧸ S₂ := QuotientGroup.mk' S₂
  let T' : Fin (2 * h' + 2) → _root_.Subgroup G := fun j ↦ (T j).comap π₂
  have hT'_zero : T' 0 = S₂ := by
    dsimp only [T']
    rw [hT.apply_zero]
    ext x
    simp only [_root_.Subgroup.mem_comap, _root_.Subgroup.mem_bot]
    exact QuotientGroup.eq_one_iff x
  let S : Fin (2 * (h' + 1) + 2) → _root_.Subgroup G := fun i ↦
    if h0 : (i : ℕ) = 0 then ⊥
    else if _h1 : (i : ℕ) = 1 then S₁
    else T' ⟨(i : ℕ) - 2, by omega⟩
  refine ⟨S, by simp [S], ?_, ?_, ?_, fun i _ ↦ ?_⟩
  · have hn0 : ¬ ((⟨2 * (h' + 1) + 1, by omega⟩ : Fin (2 * (h' + 1) + 2)) : ℕ) = 0 := by simp
    have hn1 : ¬ ((⟨2 * (h' + 1) + 1, by omega⟩ : Fin (2 * (h' + 1) + 2)) : ℕ) = 1 := by simp
    simp only [S, hn0, hn1, ↓reduceDIte]
    have hlast : (⟨((⟨2 * (h' + 1) + 1, by omega⟩ : Fin (2 * (h' + 1) + 2)) : ℕ) - 2,
        by omega⟩ : Fin (2 * h' + 2)) = ⟨2 * h' + 1, by omega⟩ :=
      Fin.ext (by change (2 * (h' + 1) + 1) - 2 = 2 * h' + 1; omega)
    rw [hlast]
    dsimp only [T']
    rw [hT.apply_last, _root_.Subgroup.comap_top]
  · intro i j hij
    dsimp only [S]
    have hS₁_le_T' : ∀ k : Fin (2 * h' + 2), S₁ ≤ T' k := fun k ↦
      hS₁₂.trans (hT'_zero ▸ _root_.Subgroup.comap_mono (hT.monotone (Fin.zero_le k)))
    split_ifs with hi0 hi1 hj0 hj1 hj0 hj1
    · exact le_rfl
    · exact bot_le
    · exact bot_le
    · exfalso; exact absurd hij (by omega)
    · exact le_rfl
    · exact hS₁_le_T' _
    · exfalso; exact absurd hij (by omega)
    · exfalso; exact absurd hij (by omega)
    · exact _root_.Subgroup.comap_mono (hT.monotone (by simp only [Fin.le_def]; omega))
  · intro i; dsimp only [S]; split_ifs
    · exact _root_.Subgroup.normal_bot
    · exact ‹S₁.Normal›
    · exact (hT.normal _).comap π₂
  · by_cases hi0 : (i : ℕ) = 0
    · have hiz : i = 0 := Fin.ext hi0
      subst hiz
      have hS0 : S (0 : Fin (2 * (h' + 1) + 1)).castSucc = ⊥ := rfl
      have hS1 : S (0 : Fin (2 * (h' + 1) + 1)).succ = S₁ := by dsimp only [S]; simp
      let _ : (S (0 : Fin (2 * (h' + 1) + 1)).castSucc).Normal := _root_.Subgroup.normal_bot
      let e0 : (↥(S (0 : Fin (2 * (h' + 1) + 1)).succ) ⧸
          (S (0 : Fin (2 * (h' + 1) + 1)).castSucc).subgroupOf
            (S (0 : Fin (2 * (h' + 1) + 1)).succ)) ≃* S₁ :=
        (QuotientGroup.quotientMulEquivOfEq (by rw [hS0, _root_.Subgroup.bot_subgroupOf])).trans
          (QuotientGroup.quotientBot.trans (_root_.MulEquiv.subgroupCongr hS1))
      split_ifs with hev
      · exact e0.isSolvable_congr.mpr inferInstance
      · exfalso; exact hev (by simp)
    · by_cases hi1 : (i : ℕ) = 1
      · have hS1 : S i.castSucc = S₁ := by
          have h1 : (i.castSucc : ℕ) = 1 := by simp [hi1]
          simp only [S, h1, one_ne_zero, ↓reduceDIte]
        have hS2 : S i.succ = S₂ := by
          have h2 : (i.succ : ℕ) = 2 := by simp [hi1]
          have h20 : (2 : ℕ) ≠ 0 := by decide
          have h21 : (2 : ℕ) ≠ 1 := by decide
          simp only [S, h2, h20, h21, ↓reduceDIte]
          have hz : (⟨2 - 2, by omega⟩ : Fin (2 * h' + 2)) = 0 := rfl
          rw [hz]; exact hT'_zero
        let _ : (S i.castSucc).Normal := hS1 ▸ ‹S₁.Normal›
        let e1 : (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) ≃*
            (↥S₂ ⧸ S₁.subgroupOf S₂) :=
          QuotientGroup.equivQuotientSubgroupOfOfEq hS1 hS2
        split_ifs with hev
        · exfalso; rw [hi1] at hev; revert hev; decide
        · exact h21.of_mulEquiv e1.symm
      · let j : Fin (2 * h' + 1) := ⟨(i : ℕ) - 2, by omega⟩
        have hS_cs : S i.castSucc = T' j.castSucc := by
          dsimp only [S]; split_ifs with ha hb
          · exfalso; exact hi0 (by simpa using ha)
          · exfalso; exact hi1 (by simpa using hb)
          · congr 1
        have hS_sc : S i.succ = T' j.succ := by
          dsimp only [S]; split_ifs with ha hb
          · exfalso; simp only [Fin.val_succ] at ha; omega
          · exfalso; simp only [Fin.val_succ] at hb; omega
          · congr 1; ext; simp [j]; omega
        let _ : (T j.castSucc).Normal := hT.normal j.castSucc
        let _ : (T' j.castSucc).Normal := ‹(T j.castSucc).Normal›.comap π₂
        let _ : (S i.castSucc).Normal := hS_cs ▸ inferInstance
        let eLift : ↥(S i.succ) →* ↥(T j.succ) ⧸ (T j.castSucc).subgroupOf (T j.succ) :=
          (QuotientGroup.mk' ((T j.castSucc).subgroupOf (T j.succ))).comp
            { toFun := fun ⟨x, hx⟩ ↦
                ⟨π₂ x, show π₂ x ∈ T j.succ from (hS_sc ▸ hx : x ∈ T' j.succ)⟩
              map_one' := Subtype.ext (map_one π₂)
              map_mul' := fun _ _ ↦ Subtype.ext (map_mul π₂ _ _) }
        have heLift_surj : Function.Surjective eLift := fun q ↦ by
          obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective S₂ y
          exact ⟨⟨x, hS_sc.symm ▸ hy⟩, rfl⟩
        have heLift_ker : eLift.ker = (S i.castSucc).subgroupOf (S i.succ) := by
          ext ⟨x, hx⟩
          simp only [eLift, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff, _root_.Subgroup.mem_subgroupOf, hS_cs]
          rfl
        let eFac : (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) ≃*
            (↥(T j.succ) ⧸ (T j.castSucc).subgroupOf (T j.succ)) :=
          (QuotientGroup.quotientMulEquivOfEq heLift_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective eLift heLift_surj)
        have hev_eq : Even (i : ℕ) ↔ Even (j : ℕ) := by
          have hval : (i : ℕ) = (j : ℕ) + 2 := by simp [j]; omega
          rw [hval, Nat.even_add]
          simp
        split_ifs with hev
        · exact eFac.isSolvable_congr.mpr (hT.isSolvable_factor j (hev_eq.mp hev))
        · exact (hT.isNonabelianSimpleProd_factor j (hev_eq.not.mp hev)).of_mulEquiv eFac.symm

/-- Every finite group admits an alternating insoluble series. -/
theorem Group.exists_isAlternatingInsolubleSeries (K : Type*) [Group K] [Finite K] :
    ∃ (h : ℕ) (S : Fin (2 * h + 2) → _root_.Subgroup K),
      Group.IsAlternatingInsolubleSeries h S := by
  suffices hmain : ∀ n : ℕ, ∀ (G : Type _) [Group G] [Finite G], Nat.card G ≤ n →
      ∃ (h : ℕ) (S : Fin (2 * h + 2) → _root_.Subgroup G),
        Group.IsAlternatingInsolubleSeries h S by
    exact hmain (Nat.card K) K le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcard
    by_cases hsolv : _root_.Group.IsSolvable G
    · obtain ⟨S, hS⟩ := exists_series_of_isSolvable (K := G)
      exact ⟨0, S, hS⟩
    · let S₁ : _root_.Subgroup G := _root_.Subgroup.solvableRadical G
      let Q₁ := G ⧸ S₁
      let π₁ : G →* Q₁ := QuotientGroup.mk' S₁
      have hS₁_ne : S₁ ≠ ⊤ := fun htop ↦
        hsolv (_root_.Subgroup.solvableRadical_eq_top_iff.mp htop)
      have : Nontrivial Q₁ := QuotientGroup.nontrivial_iff.mpr hS₁_ne
      have hSoc_prod : Group.IsNonabelianSimpleProd (_root_.Subgroup.socle Q₁) :=
        Subgroup.isNonabelianSimpleProd_socle_of_solvableRadical_eq_bot
          _root_.Subgroup.solvableRadical_quotient_solvableRadical_eq_bot
      have hSoc_ne : _root_.Subgroup.socle Q₁ ≠ ⊥ := _root_.Subgroup.socle_ne_bot_of_finite
      let S₂ : _root_.Subgroup G := (_root_.Subgroup.socle Q₁).comap π₁
      have hS₂_norm : S₂.Normal := _root_.Subgroup.instNormalSocle.comap π₁
      have hS₁₂ : S₁ ≤ S₂ := QuotientGroup.le_comap_mk' S₁ (_root_.Subgroup.socle Q₁)
      have hS₂_ne : S₂ ≠ ⊥ := fun hbot ↦ by
        have hmap : S₂.map π₁ = ⊥ := by rw [hbot, _root_.Subgroup.map_bot]
        rw [_root_.Subgroup.map_comap_eq_self_of_surjective
          (QuotientGroup.mk'_surjective S₁)] at hmap
        exact hSoc_ne hmap
      have hcardS₂ : 1 < Nat.card S₂ := S₂.one_lt_card_iff_ne_bot.mpr hS₂_ne
      have hcardQ₂ : Nat.card (G ⧸ S₂) < n := by
        have hmul := S₂.card_mul_index
        rw [S₂.index_eq_card] at hmul
        have hpos : 0 < Nat.card (G ⧸ S₂) := Nat.card_pos
        nlinarith
      obtain ⟨h', T, hT⟩ := ih (Nat.card (G ⧸ S₂)) hcardQ₂ (G ⧸ S₂) le_rfl
      let ψ : ↥S₂ →* _root_.Subgroup.socle Q₁ :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨π₁ x, hx⟩
          map_one' := Subtype.ext (map_one π₁)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul π₁ _ _) }
      have hψ_surj : Function.Surjective ψ := fun ⟨q, hq⟩ ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective S₁ q
        exact ⟨⟨x, hq⟩, rfl⟩
      have hψ_ker : ψ.ker = S₁.subgroupOf S₂ := by
        ext ⟨x, hx⟩
        simp only [MonoidHom.mem_ker, Subtype.ext_iff, _root_.Subgroup.coe_one,
          _root_.Subgroup.mem_subgroupOf]
        exact QuotientGroup.eq_one_iff x
      have h21 : Group.IsNonabelianSimpleProd (↥S₂ ⧸ S₁.subgroupOf S₂) :=
        hSoc_prod.of_mulEquiv
          ((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)).symm
      obtain ⟨S, hS⟩ := splice_alternatingInsolubleSeries S₁ S₂ hS₁₂ h21 hT
      exact ⟨h' + 1, S, hS⟩

/-- The *insoluble length* $\lambda(K)$ of a group $K$, defined as the least $h \in \mathbb{N}$
such that $K$ admits an alternating insoluble series of parameter $h$. -/
@[expose]
noncomputable def Group.insolubleLength (K : Type*) [Group K] : ℕ :=
  sInf {h : ℕ | ∃ S : Fin (2 * h + 2) → _root_.Subgroup K, Group.IsAlternatingInsolubleSeries h S}

/-- Definitional equality unfolding `PaperLib.Group.insolubleLength`. -/
theorem Group.insolubleLength_def (K : Type*) [Group K] :
    Group.insolubleLength K =
      sInf {h : ℕ | ∃ S : Fin (2 * h + 2) → _root_.Subgroup K,
        Group.IsAlternatingInsolubleSeries h S} := rfl

/-- Any alternating insoluble series of parameter $h$ in $K$ bounds
`PaperLib.Group.insolubleLength K ≤ h`. -/
theorem Group.insolubleLength_le_of_isAlternatingInsolubleSeries {K : Type*} [Group K] {h : ℕ}
    {S : Fin (2 * h + 2) → _root_.Subgroup K} (hS : Group.IsAlternatingInsolubleSeries h S) :
    Group.insolubleLength K ≤ h :=
  Nat.sInf_le ⟨S, hS⟩

/-- Every finite group $K$ admits an alternating insoluble series realizing
`PaperLib.Group.insolubleLength K`. -/
theorem Group.exists_isAlternatingInsolubleSeries_insolubleLength (K : Type*) [Group K]
    [Finite K] :
    ∃ S : Fin (2 * Group.insolubleLength K + 2) → _root_.Subgroup K,
      Group.IsAlternatingInsolubleSeries (Group.insolubleLength K) S :=
  Nat.sInf_mem (s := {h : ℕ | ∃ S : Fin (2 * h + 2) → _root_.Subgroup K,
      Group.IsAlternatingInsolubleSeries h S})
    (let ⟨h, S, hS⟩ := Group.exists_isAlternatingInsolubleSeries K; ⟨h, S, hS⟩)

/-- For a finite group $K$, `PaperLib.Group.insolubleLength K ≤ h` iff $K$ admits an alternating
insoluble series of parameter $h$. -/
theorem Group.insolubleLength_le_iff {K : Type*} [Group K] [Finite K] {h : ℕ} :
    Group.insolubleLength K ≤ h ↔
      ∃ S : Fin (2 * h + 2) → _root_.Subgroup K, Group.IsAlternatingInsolubleSeries h S := by
  refine ⟨fun hle ↦ ?_, fun ⟨S, hS⟩ ↦ Group.insolubleLength_le_of_isAlternatingInsolubleSeries hS⟩
  obtain ⟨S₀, hS₀⟩ := Group.exists_isAlternatingInsolubleSeries_insolubleLength K
  exact hS₀.pad hle

/-- Every solvable group has insoluble length $0$. -/
@[simp]
theorem Group.insolubleLength_eq_zero_of_isSolvable (K : Type*) [Group K]
    [_root_.Group.IsSolvable K] :
    Group.insolubleLength K = 0 := by
  obtain ⟨S, hS⟩ := exists_series_of_isSolvable (K := K)
  exact Nat.eq_zero_of_le_zero (Group.insolubleLength_le_of_isAlternatingInsolubleSeries hS)

/-- A finite group $K$ has insoluble length $0$ if and only if $K$ is solvable. -/
theorem Group.insolubleLength_eq_zero_iff {K : Type*} [Group K] [Finite K] :
    Group.insolubleLength K = 0 ↔ _root_.Group.IsSolvable K := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ Group.insolubleLength_eq_zero_of_isSolvable K⟩
  obtain ⟨S, hS⟩ := Group.insolubleLength_le_iff.mp h0.le
  let _ : (S 0).Normal := hS.normal 0
  have hev : Even ((0 : Fin 1) : ℕ) := by decide
  have hsolv := hS.isSolvable_factor 0 hev
  have hS0 : S 0 = ⊥ := hS.apply_zero
  have hS1 : S 1 = ⊤ := hS.apply_last
  let e : (↥(S 1) ⧸ (S 0).subgroupOf (S 1)) ≃* K :=
    (QuotientGroup.quotientMulEquivOfEq (by simp [hS0])).trans
      (QuotientGroup.quotientBot.trans
        ((_root_.MulEquiv.subgroupCongr hS1).trans _root_.Subgroup.topEquiv))
  exact e.isSolvable_congr.mp hsolv

/-- A finite group $K$ has positive insoluble length if and only if $K$ is non-solvable. -/
theorem Group.pos_insolubleLength_iff {K : Type*} [Group K] [Finite K] :
    0 < Group.insolubleLength K ↔ ¬ _root_.Group.IsSolvable K := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Group.insolubleLength_eq_zero_iff]

/-- Isomorphic groups have the same insoluble length across arbitrary universes. -/
theorem MulEquiv.insolubleLength_eq {K : Type u} {L : Type v} [Group K] [Group L] (e : K ≃* L) :
    Group.insolubleLength K = Group.insolubleLength L := by
  simp only [Group.insolubleLength_def]
  congr 1; ext h; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨S, hS⟩ ↦ ⟨_, hS.map_mulEquiv e⟩, fun ⟨T, hT⟩ ↦ ⟨_, hT.map_mulEquiv e.symm⟩⟩

/-- Surjective homomorphisms from finite groups do not increase insoluble length. -/
theorem Group.insolubleLength_le_of_surjective {K : Type u} {L : Type v} [Group K] [Group L]
    [Finite K] (φ : K →* L) (hφ : Function.Surjective φ) :
    Group.insolubleLength L ≤ Group.insolubleLength K := by
  obtain ⟨S, hS⟩ := Group.exists_isAlternatingInsolubleSeries_insolubleLength K
  exact Group.insolubleLength_le_of_isAlternatingInsolubleSeries (hS.map_of_surjective φ hφ)

end InsolubleLength

/-! ### Concrete witnesses and unboundedness via iterated wreath products -/

section Witnesses

/-- The alternating group $A_5$ has insoluble length $1$. -/
theorem Group.insolubleLength_alternatingGroup_fin_five :
    Group.insolubleLength (alternatingGroup (Fin 5)) = 1 := by
  have hle : Group.insolubleLength (alternatingGroup (Fin 5)) ≤ 1 := by
    let S : Fin 4 → _root_.Subgroup (alternatingGroup (Fin 5)) := fun i ↦
      if (i : ℕ) ≤ 1 then ⊥ else ⊤
    refine Group.insolubleLength_le_of_isAlternatingInsolubleSeries (h := 1) (S := S)
      ⟨by simp [S], by simp [S], fun i j hij ↦ ?_, fun i ↦ ?_, fun i _ ↦ ?_⟩
    · dsimp only [S]
      split_ifs with hi hj hj
      · exact le_rfl
      · exact bot_le
      · exfalso; have : (i : ℕ) ≤ (j : ℕ) := hij; omega
      · exact le_rfl
    · dsimp only [S]; split_ifs
      · exact _root_.Subgroup.normal_bot
      · exact _root_.Subgroup.normal_top
    · by_cases hi1 : (i : ℕ) = 1
      · have hodd : ¬ Even (i : ℕ) := by rw [hi1]; decide
        simp only [hodd, ↓reduceIte]
        have hbot1 : S i.castSucc = ⊥ := by simp [S, hi1]
        have htop2 : S i.succ = ⊤ := by simp [S, hi1]
        have e : (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) ≃*
            alternatingGroup (Fin 5) :=
          (QuotientGroup.quotientMulEquivOfEq (by rw [hbot1, _root_.Subgroup.bot_subgroupOf])).trans
            (QuotientGroup.quotientBot.trans
              ((_root_.MulEquiv.subgroupCongr htop2).trans _root_.Subgroup.topEquiv))
        exact Group.IsNonabelianSimpleProd.of_isNonabelianSimple.of_mulEquiv e.symm
      · have hev : Even (i : ℕ) := by
          have h02 : (i : ℕ) = 0 ∨ (i : ℕ) = 2 := by omega
          rcases h02 with h0 | h2 <;> [rw [h0]; rw [h2]] <;> decide
        simp only [hev, ↓reduceIte]
        have hEq : S i.castSucc = S i.succ := by
          have h02 : (i : ℕ) = 0 ∨ (i : ℕ) = 2 := by omega
          rcases h02 with h0 | h2
          · simp [S, h0]
          · simp [S, h2]
        have : Subsingleton (↥(S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ)) := by
          have : (S i.castSucc).subgroupOf (S i.succ) = ⊤ := by
            rw [hEq, _root_.Subgroup.subgroupOf_self]
          rw [this]; exact QuotientGroup.subsingleton_quotient_top
        infer_instance
  have hne : Group.insolubleLength (alternatingGroup (Fin 5)) ≠ 0 := by
    rw [ne_eq, Group.insolubleLength_eq_zero_iff]
    exact _root_.Group.IsNonabelianSimple.not_isSolvable
  omega

private lemma commutator_base_left {D : Type u} {T : Type v} [Group D] [Group T]
    (g x : D ≀ᵣ T) (hx : x.right = 1) (z : T) :
    ⁅g, x⁆.left z = g.left z * x.left (g.right⁻¹ * z) * (g.left z)⁻¹ * (x.left z)⁻¹ := by
  rw [commutatorElement_def]
  simp only [RegularWreathProduct.mul_left, RegularWreathProduct.mul_right,
    RegularWreathProduct.inv_left, RegularWreathProduct.inv_right,
    _root_.Pi.mul_apply, _root_.Pi.inv_apply, hx, mul_one, mul_inv_cancel, mul_inv_cancel_left]

private lemma restrict_alternatingInsolubleSeries {W : Type u} [Group W]
    {h : ℕ} {S : Fin (2 * h + 2) → _root_.Subgroup W}
    (hS : Group.IsAlternatingInsolubleSeries h S) {j : ℕ} (hj : j < 2 * h + 1) (hodd : ¬ Even j) :
    Group.insolubleLength ↥(S ⟨j, by omega⟩) ≤ j / 2 := by
  let a := j / 2
  have hj_mod : j % 2 = 1 := Nat.not_even_iff_odd.mp hodd |> Nat.odd_iff.mp
  have ha_eq : 2 * a + 1 = j := by omega
  let S' : Fin (2 * a + 2) → _root_.Subgroup ↥(S ⟨j, by omega⟩) := fun i ↦
    (S ⟨i, by omega⟩).subgroupOf (S ⟨j, by omega⟩)
  have hS'_last : S' ⟨2 * a + 1, by omega⟩ = ⊤ := by
    dsimp only [S']
    have heq : (⟨2 * a + 1, by omega⟩ : Fin (2 * h + 2)) = ⟨j, by omega⟩ := Fin.ext ha_eq
    rw [heq, _root_.Subgroup.subgroupOf_self]
  refine Group.insolubleLength_le_of_isAlternatingInsolubleSeries
    ⟨by simp [S', hS.apply_zero], hS'_last,
      fun _ _ h12 ↦ _root_.Subgroup.subgroupOf_mono _ (hS.monotone h12), fun i ↦ by
        have := hS.normal ⟨i, by omega⟩
        exact _root_.Subgroup.normal_subgroupOf,
      fun i _ ↦ ?_⟩
  let i' : Fin (2 * h + 1) := ⟨i, by omega⟩
  have hle_succ : S i'.succ ≤ S ⟨j, by omega⟩ := hS.monotone (by
    simp only [Fin.le_def, Fin.val_succ, i']; omega)
  let _ : (S i'.castSucc).Normal := hS.normal i'.castSucc
  let _ : (S ⟨i.castSucc, by omega⟩).Normal := hS.normal ⟨i.castSucc, by omega⟩
  let _ : (S' i.castSucc).Normal := _root_.Subgroup.normal_subgroupOf
  let eSub : ↥(S' i.succ) ≃* ↥(S i'.succ) := _root_.Subgroup.subgroupOfEquivOfLe hle_succ
  have hmap : ((S' i.castSucc).subgroupOf (S' i.succ)).map eSub.toMonoidHom =
      (S i'.castSucc).subgroupOf (S i'.succ) := by
    ext ⟨x, hx⟩
    simp only [_root_.Subgroup.mem_map, _root_.Subgroup.mem_subgroupOf,
      _root_.MulEquiv.coe_toMonoidHom]
    refine ⟨?_, fun hx_cast ↦ ⟨⟨⟨x, hle_succ hx⟩, hx⟩, hx_cast, rfl⟩⟩
    rintro ⟨⟨⟨y, hy_j⟩, hy_s⟩, hy_c, hxy⟩
    have heq : y = x := congrArg Subtype.val hxy
    exact heq ▸ hy_c
  let eFac : (↥(S' i.succ) ⧸ (S' i.castSucc).subgroupOf (S' i.succ)) ≃*
      (↥(S i'.succ) ⧸ (S i'.castSucc).subgroupOf (S i'.succ)) :=
    QuotientGroup.congr _ _ eSub hmap
  split_ifs with hev
  · exact eFac.isSolvable_congr.mpr (hS.isSolvable_factor i' hev)
  · exact (hS.isNonabelianSimpleProd_factor i' hev).of_mulEquiv eFac.symm

private lemma exists_odd_step_map_rightHom_eq_top {D : Type u} {T : Type v}
    [Group D] [Group T] [_root_.Group.IsNonabelianSimple T]
    {h : ℕ} {S : Fin (2 * h + 2) → _root_.Subgroup (D ≀ᵣ T)}
    (hS : Group.IsAlternatingInsolubleSeries h S) :
    ∃ jIdx : Fin (2 * h + 1), ¬ Even (jIdx : ℕ) ∧
      S jIdx.castSucc ≤ (RegularWreathProduct.rightHom : D ≀ᵣ T →* T).ker ∧
      (S jIdx.succ).map RegularWreathProduct.rightHom = ⊤ := by
  classical
  let π : D ≀ᵣ T →* T := RegularWreathProduct.rightHom
  have hπ_surj : Function.Surjective π := fun t ↦ ⟨RegularWreathProduct.inl t, rfl⟩
  have hmap_dich : ∀ i : Fin (2 * h + 2), (S i).map π = ⊥ ∨ (S i).map π = ⊤ := fun i ↦
    let _ := (hS.normal i).map π hπ_surj
    _root_.Subgroup.Normal.eq_bot_or_eq_top ((S i).map π)
  let P : ℕ → Prop := fun k ↦ ∃ hk : k < 2 * h + 2, (S ⟨k, hk⟩).map π = ⊤
  have hP_nonempty : ∃ k, P k := ⟨2 * h + 1, by omega, by
    have htop : S ⟨2 * h + 1, by omega⟩ = ⊤ := hS.apply_last
    rw [htop, _root_.Subgroup.map_top_of_surjective π hπ_surj]⟩
  let m := Nat.find hP_nonempty
  obtain ⟨hm_lt, hm_top⟩ := Nat.find_spec hP_nonempty
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hbot : (S ⟨m, hm_lt⟩).map π = ⊥ := by
      rw [show (⟨m, hm_lt⟩ : Fin (2 * h + 2)) = 0 from Fin.ext hm0, hS.apply_zero,
        _root_.Subgroup.map_bot]
    exact bot_ne_top (hbot.symm.trans hm_top)
  let j : ℕ := m - 1
  have hj_lt : j < 2 * h + 1 := by omega
  let jIdx : Fin (2 * h + 1) := ⟨j, hj_lt⟩
  have hj_succ : jIdx.succ = ⟨m, hm_lt⟩ := Fin.ext (by simp [jIdx, j]; omega)
  have hj_le_B : S jIdx.castSucc ≤ π.ker := by
    have hnot : ¬ P j := Nat.find_min hP_nonempty (by omega)
    have hne : (S jIdx.castSucc).map π ≠ ⊤ := fun htop ↦ hnot ⟨by omega, htop⟩
    have hbot : (S jIdx.castSucc).map π = ⊥ := (hmap_dich jIdx.castSucc).resolve_right hne
    exact (_root_.Subgroup.map_eq_bot_iff _).mp hbot
  have hodd_j : ¬ Even (jIdx : ℕ) := by
    intro hev
    let _ : (S jIdx.castSucc).Normal := hS.normal jIdx.castSucc
    let ψ : ↥(S jIdx.succ) →* T := π.comp (S jIdx.succ).subtype
    have hψ_surj : Function.Surjective ψ := fun t ↦ by
      have hmem : t ∈ (S jIdx.succ).map π := (hj_succ ▸ hm_top).symm ▸ _root_.Subgroup.mem_top t
      obtain ⟨w, hw, rfl⟩ := _root_.Subgroup.mem_map.mp hmem
      exact ⟨⟨w, hw⟩, rfl⟩
    have hker : (S jIdx.castSucc).subgroupOf (S jIdx.succ) ≤ ψ.ker := fun ⟨w, _⟩ hw ↦
      hj_le_B (_root_.Subgroup.mem_subgroupOf.mp hw)
    let ψbar : (↥(S jIdx.succ) ⧸ (S jIdx.castSucc).subgroupOf (S jIdx.succ)) →* T :=
      QuotientGroup.lift _ ψ hker
    have hψbar_surj : Function.Surjective ψbar := fun t ↦ by
      obtain ⟨w, rfl⟩ := hψ_surj t; exact ⟨QuotientGroup.mk w, rfl⟩
    have := hS.isSolvable_factor jIdx hev
    exact _root_.Group.IsNonabelianSimple.not_isSolvable (T := T)
      (_root_.Group.isSolvable_of_surjective hψbar_surj)
  exact ⟨jIdx, hodd_j, hj_le_B, hj_succ ▸ hm_top⟩

/-- Taking a regular wreath product with a finite nonabelian simple top group strictly increases
insoluble length: $\lambda(D) + 1 \le \lambda(D \wr_r T)$. -/
theorem Group.succ_insolubleLength_le_regularWreathProduct {D : Type u} {T : Type v}
    [Group D] [Finite D] [Group T] [Finite T] [_root_.Group.IsNonabelianSimple T] :
    Group.insolubleLength D + 1 ≤ Group.insolubleLength (D ≀ᵣ T) := by
  classical
  let W := D ≀ᵣ T
  let h := Group.insolubleLength W
  obtain ⟨S, hS⟩ := Group.exists_isAlternatingInsolubleSeries_insolubleLength W
  let π : W →* T := RegularWreathProduct.rightHom
  let B : _root_.Subgroup W := π.ker
  have hB_norm : B.Normal := inferInstance
  obtain ⟨jIdx, hodd_j, hj_le_B, hm_top⟩ := exists_odd_step_map_rightHom_eq_top hS
  let _ : (S jIdx.castSucc).Normal := hS.normal jIdx.castSucc
  let ψ : ↥(S jIdx.succ) →* T := π.comp (S jIdx.succ).subtype
  have hψ_surj : Function.Surjective ψ := fun t ↦ by
    obtain ⟨w, hw, rfl⟩ := _root_.Subgroup.mem_map.mp (hm_top.symm ▸ _root_.Subgroup.mem_top t)
    exact ⟨⟨w, hw⟩, rfl⟩
  let Q := ↥(S jIdx.succ) ⧸ (S jIdx.castSucc).subgroupOf (S jIdx.succ)
  have hQ_prod : Group.IsNonabelianSimpleProd Q := hS.isNonabelianSimpleProd_factor jIdx hodd_j
  let qmk : ↥(S jIdx.succ) →* Q := QuotientGroup.mk' ((S jIdx.castSucc).subgroupOf (S jIdx.succ))
  let N : _root_.Subgroup Q := ψ.ker.map qmk
  have hN_norm : N.Normal :=
    _root_.Subgroup.Normal.map inferInstance qmk (QuotientGroup.mk'_surjective _)
  let M : _root_.Subgroup Q := _root_.Subgroup.centralizer (N : Set Q)
  have hNM_sup : N ⊔ M = ⊤ := hQ_prod.sup_centralizer_eq_top N
  have hU_surj : ∀ r : T, ∃ u : ↥(S jIdx.succ), qmk u ∈ M ∧ ψ u = r := fun r ↦ by
    obtain ⟨w, rfl⟩ := hψ_surj r
    have hw_sup : qmk w ∈ N ⊔ M := hNM_sup.symm ▸ _root_.Subgroup.mem_top _
    rw [← SetLike.mem_coe, _root_.Subgroup.mul_normal N M] at hw_sup
    obtain ⟨n, hnN, m, hmM, hnm⟩ := hw_sup
    obtain ⟨k, hk_ker, rfl⟩ := _root_.Subgroup.mem_map.mp hnN
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective _ m
    have hq_eq : qmk (k * u) = qmk w := (map_mul qmk k u).trans hnm
    have hdiff : w⁻¹ * (k * u) ∈ qmk.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hq_eq, inv_mul_cancel]
    rw [QuotientGroup.ker_mk'] at hdiff
    have hdiff_ker : w⁻¹ * (k * u) ∈ ψ.ker := hj_le_B (_root_.Subgroup.mem_subgroupOf.mp hdiff)
    have hku_ker : ψ (k * u) = ψ w := by
      have := MonoidHom.mem_ker.mp hdiff_ker
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, mul_one] at this
      exact this
    exact ⟨u, hmM, by rw [← hku_ker, map_mul, MonoidHom.mem_ker.mp hk_ker, one_mul]⟩
  have hex_tr : ∃ t r : T, t ≠ 1 ∧ r ≠ 1 ∧ r ≠ t⁻¹ := by
    by_contra hall; push Not at hall
    exact _root_.Group.IsNonabelianSimple.not_isMulCommutative (G := T) (.of_comm fun a b ↦ by
      by_cases ha : a = 1; · simp [ha]
      by_cases hb : b = 1; · simp [hb]
      have hba : b = a⁻¹ := hall a b ha hb
      rw [hba, mul_inv_cancel, inv_mul_cancel])
  obtain ⟨t, r, ht1, hr1, hrt⟩ := hex_tr
  obtain ⟨⟨s, hsS⟩, hs_right⟩ := hψ_surj t
  have hs_right' : s.right = t := hs_right
  obtain ⟨⟨u, huS⟩, huM, hu_right⟩ := hU_surj r
  have hu_right' : u.right = r := hu_right
  have hev_surj : ∀ d : D, ∃ e ∈ S jIdx.castSucc, e.left 1 = d := fun d ↦ by
    let x : W := ⟨_root_.Pi.mulSingle 1 d⁻¹, 1⟩
    have hxB : x ∈ B := rfl
    let c : W := ⁅s, x⁆
    have hcS : c ∈ S jIdx.succ := by
      dsimp only [c]; rw [commutatorElement_def, mul_assoc s, mul_assoc s]
      exact (S jIdx.succ).mul_mem hsS
        ((hS.normal jIdx.succ).conj_mem s⁻¹ ((S jIdx.succ).inv_mem hsS) x)
    have hcB : c ∈ B := B.mul_mem (hB_norm.conj_mem x hxB s) (B.inv_mem hxB)
    have hc_left_one : c.left 1 = d := by
      have htinv : t⁻¹ ≠ 1 := inv_ne_one.mpr ht1
      rw [commutator_base_left s x rfl 1, hs_right']; simp [x, htinv]
    have hc_left_ne : ∀ z : T, z ≠ 1 → z ≠ t → c.left z = 1 := fun z hz1 hzt ↦ by
      have htz : t⁻¹ * z ≠ 1 := fun heq ↦ hzt (by simpa using (eq_mul_of_inv_mul_eq heq))
      rw [commutator_base_left s x rfl z, hs_right']; simp [x, hz1, htz]
    let e : W := ⁅u, c⁆
    have heS : e ∈ S jIdx.succ := by
      dsimp only [e]; rw [commutatorElement_def, mul_assoc u, mul_assoc u]
      exact (S jIdx.succ).mul_mem huS
        ((hS.normal jIdx.succ).conj_mem u⁻¹ ((S jIdx.succ).inv_mem huS) c)
    have he_mem : (⟨e, heS⟩ : S jIdx.succ) ∈ qmk.ker := by
      rw [MonoidHom.mem_ker]
      have hq_e : qmk ⟨e, heS⟩ = ⁅qmk ⟨u, huS⟩, qmk ⟨c, hcS⟩⁆ :=
        show qmk ⁅(⟨u, huS⟩ : S jIdx.succ), ⟨c, hcS⟩⁆ = _ from
          map_commutatorElement qmk ⟨u, huS⟩ ⟨c, hcS⟩
      have hcN : qmk ⟨c, hcS⟩ ∈ N := _root_.Subgroup.mem_map_of_mem qmk hcB
      have hcomm1 : qmk ⟨u, huS⟩ * qmk ⟨c, hcS⟩ = qmk ⟨c, hcS⟩ * qmk ⟨u, huS⟩ :=
        (_root_.Subgroup.mem_centralizer_iff.mp huM _ hcN).symm
      rw [hq_e, commutatorElement_eq_one_iff_mul_comm.mpr hcomm1]
    rw [QuotientGroup.ker_mk', _root_.Subgroup.mem_subgroupOf] at he_mem
    have hc_right : c.right = 1 := hcB
    have he_left_one : e.left 1 = d⁻¹ := by
      have hrinv1 : r⁻¹ ≠ 1 := inv_ne_one.mpr hr1
      have hrinvt : r⁻¹ ≠ t := fun heq ↦ hrt (inv_eq_iff_eq_inv.mp heq)
      have hcr : c.left (r⁻¹ * 1) = 1 := hc_left_ne (r⁻¹ * 1) (by simpa using hrinv1)
        (by simpa using hrinvt)
      rw [commutator_base_left u c hc_right 1, hu_right', hcr, hc_left_one]; simp
    have heB : e ∈ B := hj_le_B he_mem
    have her : e.right = 1 := heB
    exact ⟨e⁻¹, (S jIdx.castSucc).inv_mem he_mem, by
      rw [RegularWreathProduct.inv_left]; dsimp only
      rw [her, one_mul, _root_.Pi.inv_apply, he_left_one, inv_inv]⟩
  let ev : ↥(S jIdx.castSucc) →* D :=
    { toFun := fun w ↦ w.1.left 1
      map_one' := rfl
      map_mul' := fun w₁ w₂ ↦ by
        have hw₁ : w₁.1.right = 1 := hj_le_B w₁.2
        rw [_root_.Subgroup.coe_mul, RegularWreathProduct.mul_left, _root_.Pi.mul_apply, hw₁,
          inv_one, one_mul] }
  have hev' : Function.Surjective ev := fun d ↦ let ⟨e, he, hed⟩ := hev_surj d; ⟨⟨e, he⟩, hed⟩
  have hD_le : Group.insolubleLength D ≤ Group.insolubleLength ↥(S jIdx.castSucc) :=
    Group.insolubleLength_le_of_surjective ev hev'
  have hSj_le : Group.insolubleLength ↥(S jIdx.castSucc) ≤ (jIdx : ℕ) / 2 :=
    restrict_alternatingInsolubleSeries hS jIdx.isLt hodd_j
  have hj_mod : (jIdx : ℕ) % 2 = 1 := Nat.not_even_iff_odd.mp hodd_j |> Nat.odd_iff.mp
  have h_le : Group.insolubleLength D + 1 ≤ h := by
    have : (jIdx : ℕ) < 2 * h + 1 := jIdx.isLt
    omega
  exact h_le

/-- Iterated regular wreath product with $A_5$: $G_0 = A_5$ and $G_{n+1} = G_n \wr_r A_5$. -/
@[expose]
def Group.iterWreathA5 : ℕ → Type
  | 0 => alternatingGroup (Fin 5)
  | n + 1 => RegularWreathProduct (Group.iterWreathA5 n) (alternatingGroup (Fin 5))

/-- Base case `PaperLib.Group.iterWreathA5 0 = alternatingGroup (Fin 5)`. -/
@[simp]
theorem Group.iterWreathA5_zero : Group.iterWreathA5 0 = alternatingGroup (Fin 5) := rfl

/-- Recursive step
`PaperLib.Group.iterWreathA5 (n + 1) = PaperLib.Group.iterWreathA5 n ≀ᵣ alternatingGroup (Fin 5)`.
-/
@[simp]
theorem Group.iterWreathA5_succ (n : ℕ) :
    Group.iterWreathA5 (n + 1) = (Group.iterWreathA5 n ≀ᵣ alternatingGroup (Fin 5)) := rfl

/-- Group instance on `PaperLib.Group.iterWreathA5 n` for every $n \in \mathbb{N}$. -/
instance Group.instGroupIterWreathA5 (n : ℕ) : Group (Group.iterWreathA5 n) :=
  Nat.rec (motive := fun k ↦ Group (Group.iterWreathA5 k))
    (inferInstanceAs (Group (alternatingGroup (Fin 5))))
    (fun k ih ↦
      let _ := ih
      inferInstanceAs (Group (Group.iterWreathA5 k ≀ᵣ alternatingGroup (Fin 5))))
    n

/-- Finiteness instance on `PaperLib.Group.iterWreathA5 n` for every $n \in \mathbb{N}$. -/
instance Group.instFiniteIterWreathA5 (n : ℕ) : Finite (Group.iterWreathA5 n) :=
  Nat.rec (motive := fun k ↦ Finite (Group.iterWreathA5 k))
    (inferInstanceAs (Finite (alternatingGroup (Fin 5))))
    (fun k ih ↦
      let _ := ih
      inferInstanceAs (Finite (Group.iterWreathA5 k ≀ᵣ alternatingGroup (Fin 5))))
    n

/-- The iterated wreath product `PaperLib.Group.iterWreathA5 n` has insoluble length at least
$n + 1$, showing that finite groups have unbounded insoluble length. -/
theorem Group.le_insolubleLength_iterWreathA5 (n : ℕ) :
    n + 1 ≤ Group.insolubleLength (Group.iterWreathA5 n) := by
  induction n with
  | zero =>
    let e : Group.iterWreathA5 0 ≃* alternatingGroup (Fin 5) :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl }
    rw [PaperLib.MulEquiv.insolubleLength_eq e, Group.insolubleLength_alternatingGroup_fin_five]
  | succ n ih =>
    let e : Group.iterWreathA5 (n + 1) ≃*
        (Group.iterWreathA5 n ≀ᵣ alternatingGroup (Fin 5)) :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl }
    have hstep : Group.insolubleLength (Group.iterWreathA5 n) + 1 ≤
        Group.insolubleLength (Group.iterWreathA5 n ≀ᵣ alternatingGroup (Fin 5)) :=
      Group.succ_insolubleLength_le_regularWreathProduct
    rw [PaperLib.MulEquiv.insolubleLength_eq e]
    omega

end Witnesses

end PaperLib
