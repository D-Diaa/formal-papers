module

public import PaperLib.GroupTheory.Semigroup.IdealExtension
public import PaperLib.GroupTheory.Semigroup.Presentation
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice
public import PaperLib.Order.Lattice.Neutral
import Mathlib.Algebra.Group.ULift

/-!
# Varieties of Semigroups, Birkhoff Completeness, Kalicki–Scott Atoms, and Volkov Neutrality

This module develops the equational theory and complete lattice of semigroup varieties:

1. **Semigroup identities and fully invariant congruences**: `Semigroup.SatisfiesIdentity` with
   full Birkhoff HSP and subdirect-product closure, `Con.IsFullyInvariant` on `FreeSemigroup X`,
   `Semigroup.fullyInvariantConGen`, universe-polymorphic soundness, and Birkhoff completeness.
2. **The complete lattice `Semigroup.Variety` and relatively free semigroups**: canonical
   representation by fully invariant congruences on `FreeSemigroup ℕ`, membership `Variety.Mem`,
   `CompleteLattice Variety`, semantic characterizations, `ofIdentities`, `ofSemigroup`, and
   relatively free semigroups `Variety.Free` with universal property.
3. **Canonical varieties, Kalicki–Scott atoms, and Volkov's neutrality theorem**: `zeroSemigroup`
   ($\mathbf{ZM}$), `leftZero` ($\mathbf{LZ}$), `rightZero` ($\mathbf{RZ}$), `semilattice`
   ($\mathbf{SL}$), `leftNormalBand` ($\mathbf{LNB}$), `leftRegularBand` ($\mathbf{LRB}$), `comm`,
   Kalicki–Scott atom theorems, Volkov's neutrality of $\mathbf{ZM}$ in `Variety`, and concrete
   `[Nontrivial]` separation witnesses.

## Main declarations

- `Semigroup.SatisfiesIdentity`, `Semigroup.SatisfiesIdentity.of_injective`,
  `Semigroup.SatisfiesIdentity.subsemigroup`, `Semigroup.SatisfiesIdentity.of_surjective`,
  `Semigroup.SatisfiesIdentity.quotient`, `Semigroup.SatisfiesIdentity.pi`,
  `Semigroup.SatisfiesIdentity.prod`, `Semigroup.SatisfiesIdentity.mulEquiv_iff`,
  `Semigroup.IsSubdirectProduct.satisfiesIdentity_iff`,
  `Semigroup.IsBinarySubdirectProduct.satisfiesIdentity_iff`.
- `Con.IsFullyInvariant`, `Con.isFullyInvariant_top`, `Con.isFullyInvariant_bot`,
  `Con.isFullyInvariant_sInf`, `Con.isFullyInvariant_iInf`, `Con.isFullyInvariant_inf`,
  `Con.isFullyInvariant_sup`, `Con.isFullyInvariant_sSup`, `Con.isFullyInvariant_iSup`,
  `Semigroup.fullyInvariantConGen`, `Semigroup.satisfiesIdentity_of_fullyInvariantConGen`,
  `Semigroup.fullyInvariantConGen_iff_forall_satisfiesIdentity`.
- `Semigroup.Variety`, `Semigroup.Variety.Mem`, `Semigroup.Variety.instCompleteLattice`,
  `Semigroup.Variety.le_iff_mem`, `Semigroup.Variety.ext_mem`, `Semigroup.Variety.mem_inf_iff`,
  `Semigroup.Variety.mem_sup_of_isBinarySubdirectProduct`, `Semigroup.Variety.theory_sup_iff`,
  `Semigroup.Variety.mem_bot_iff`, `Semigroup.Variety.mem_top`, `Semigroup.Variety.ofIdentities`,
  `Semigroup.Variety.ofSemigroup`, `Semigroup.Variety.freeCon`, `Semigroup.Variety.Free`,
  `Semigroup.Variety.mem_free`, `Semigroup.Variety.Free.of`, `Semigroup.Variety.Free.lift`.
- `Semigroup.Variety.zeroSemigroup`, `Semigroup.Variety.leftZero`, `Semigroup.Variety.rightZero`,
  `Semigroup.Variety.semilattice`, `Semigroup.Variety.leftNormalBand`,
  `Semigroup.Variety.leftRegularBand`, `Semigroup.Variety.comm`,
  `Semigroup.Variety.isAtom_zeroSemigroup`, `Semigroup.Variety.isAtom_leftZero`,
  `Semigroup.Variety.isAtom_rightZero`, `Semigroup.Variety.isAtom_semilattice`,
  `Semigroup.Variety.not_zeroSemigroup_le_iff`, `Semigroup.Variety.isNeutral_zeroSemigroup`,
  `Semigroup.Variety.exists_nontrivial_variety_witnesses`.
-/

@[expose] public section

universe u v w

/-! ### 1. Semigroup Identities and Fully Invariant Congruences -/

namespace Semigroup

section Identities

private lemma map_freeSemigroup_lift {X S T : Type*} [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) (ρ : X → S) (w : FreeSemigroup X) :
    f (FreeSemigroup.lift ρ w) = FreeSemigroup.lift (f ∘ ρ) w :=
  DFunLike.congr_fun
    (FreeSemigroup.hom_ext rfl : f.comp (FreeSemigroup.lift ρ) = FreeSemigroup.lift (f ∘ ρ)) w

private lemma freeSemigroup_lift_of_id {X : Type*} (w : FreeSemigroup X) :
    FreeSemigroup.lift FreeSemigroup.of w = w :=
  DFunLike.congr_fun
    (FreeSemigroup.hom_ext rfl : FreeSemigroup.lift FreeSemigroup.of = MulHom.id _) w

private lemma freeSemigroup_length_pos {X : Type*} (w : FreeSemigroup X) : 0 < w.length :=
  Nat.succ_pos _

private lemma freeSemigroup_length_mul_ge_two {X : Type*} (a b : FreeSemigroup X) :
    2 ≤ (a * b).length := by
  rw [FreeSemigroup.length_mul]
  exact Nat.add_le_add (freeSemigroup_length_pos a) (freeSemigroup_length_pos b)

private lemma freeSemigroup_length_lift_ge {X Y : Type*} (σ : X → FreeSemigroup Y)
    (w : FreeSemigroup X) : w.length ≤ (FreeSemigroup.lift σ w).length := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => exact freeSemigroup_length_pos (σ x)
  | ih2 x y _ ihy =>
    rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, map_mul, FreeSemigroup.lift_of,
      FreeSemigroup.length_mul]
    exact Nat.add_le_add (freeSemigroup_length_pos (σ x)) ihy

/-- A semigroup $S$ satisfies the identity $u = v$ if every assignment $\rho : \mathbb{N} \to S$
evaluates $u$ and $v$ to the same element of $S$. -/
def SatisfiesIdentity (S : Type*) [Semigroup S] (u v : FreeSemigroup ℕ) : Prop :=
  ∀ ρ : ℕ → S, FreeSemigroup.lift ρ u = FreeSemigroup.lift ρ v
/-- Definitional unfolding of `Semigroup.SatisfiesIdentity`. -/
lemma satisfiesIdentity_def (S : Type*) [Semigroup S] (u v : FreeSemigroup ℕ) :
    SatisfiesIdentity S u v = (∀ ρ : ℕ → S, FreeSemigroup.lift ρ u = FreeSemigroup.lift ρ v) :=
  rfl
/-- Characterization of `Semigroup.SatisfiesIdentity`. -/
@[simp, grind =] theorem satisfiesIdentity_iff {S : Type*} [Semigroup S] {u v : FreeSemigroup ℕ} :
    SatisfiesIdentity S u v ↔ ∀ ρ : ℕ → S, FreeSemigroup.lift ρ u = FreeSemigroup.lift ρ v :=
  Iff.rfl

namespace SatisfiesIdentity

/-- Reflexivity of identity satisfaction. -/
theorem refl (S : Type*) [Semigroup S] (u : FreeSemigroup ℕ) : SatisfiesIdentity S u u :=
  fun _ ↦ rfl
/-- Every subsingleton semigroup satisfies every identity. -/
theorem of_subsingleton (S : Type*) [Semigroup S] [Subsingleton S] (u v : FreeSemigroup ℕ) :
    SatisfiesIdentity S u v := fun _ ↦ Subsingleton.elim _ _

section Closure
variable {S T : Type*} [Semigroup S] [Semigroup T] {u v w u₁ v₁ u₂ v₂ : FreeSemigroup ℕ}

/-- Symmetry of identity satisfaction. -/
theorem symm (h : SatisfiesIdentity S u v) : SatisfiesIdentity S v u := fun ρ ↦ (h ρ).symm
/-- Transitivity of identity satisfaction. -/
theorem trans (h₁ : SatisfiesIdentity S u v) (h₂ : SatisfiesIdentity S v w) :
    SatisfiesIdentity S u w := fun ρ ↦ (h₁ ρ).trans (h₂ ρ)
/-- Multiplicative compatibility of identity satisfaction. -/
theorem mul (h₁ : SatisfiesIdentity S u₁ v₁) (h₂ : SatisfiesIdentity S u₂ v₂) :
    SatisfiesIdentity S (u₁ * u₂) (v₁ * v₂) := fun ρ ↦ by rw [map_mul, map_mul, h₁ ρ, h₂ ρ]
/-- Closure of identity satisfaction under variable substitutions. -/
theorem subst (h : SatisfiesIdentity S u v) (σ : ℕ → FreeSemigroup ℕ) :
    SatisfiesIdentity S (FreeSemigroup.lift σ u) (FreeSemigroup.lift σ v) := fun ρ ↦ by
  rw [map_freeSemigroup_lift, map_freeSemigroup_lift]; exact h _
/-- Identity satisfaction pulls back along injective semigroup homomorphisms. -/
theorem of_injective (hT : SatisfiesIdentity T u v) (f : S →ₙ* T) (hf : Function.Injective f) :
    SatisfiesIdentity S u v := fun ρ ↦ hf <| by
  rw [map_freeSemigroup_lift, map_freeSemigroup_lift]; exact hT (f ∘ ρ)
/-- Every subsemigroup inherits all identities of the ambient semigroup. -/
theorem subsemigroup (hS : SatisfiesIdentity S u v) (U : Subsemigroup S) :
    SatisfiesIdentity U u v := hS.of_injective (MulMemClass.subtype U) Subtype.val_injective
/-- Identity satisfaction pushes forward along surjective semigroup homomorphisms. -/
theorem of_surjective (hS : SatisfiesIdentity S u v) (f : S →ₙ* T) (hf : Function.Surjective f) :
    SatisfiesIdentity T u v := fun ρ ↦ by
  let τ : ℕ → S := fun n ↦ (hf (ρ n)).choose
  have hτ : f ∘ τ = ρ := funext fun n ↦ (hf (ρ n)).choose_spec
  rw [← hτ, ← map_freeSemigroup_lift, ← map_freeSemigroup_lift, hS τ]
/-- Every congruence quotient inherits all identities of the semigroup. -/
theorem quotient (hS : SatisfiesIdentity S u v) (c : Con S) : SatisfiesIdentity c.Quotient u v :=
  hS.of_surjective c.mkMulHom Quotient.mk''_surjective
/-- Identity satisfaction is preserved under arbitrary indexed direct products. -/
theorem pi {ι : Type*} {F : ι → Type*} [∀ i, Semigroup (F i)]
    (hF : ∀ i, SatisfiesIdentity (F i) u v) : SatisfiesIdentity (∀ i, F i) u v := fun ρ ↦
  funext fun i ↦ by
    change Pi.evalMulHom F i (FreeSemigroup.lift ρ u) = Pi.evalMulHom F i (FreeSemigroup.lift ρ v)
    rw [map_freeSemigroup_lift, map_freeSemigroup_lift]; exact hF i _
/-- Identity satisfaction is preserved under binary direct products. -/
theorem prod (hS : SatisfiesIdentity S u v) (hT : SatisfiesIdentity T u v) :
    SatisfiesIdentity (S × T) u v := fun ρ ↦ Prod.ext
  (by change MulHom.fst S T (FreeSemigroup.lift ρ u) = MulHom.fst S T (FreeSemigroup.lift ρ v)
      rw [map_freeSemigroup_lift, map_freeSemigroup_lift]; exact hS _)
  (by change MulHom.snd S T (FreeSemigroup.lift ρ u) = MulHom.snd S T (FreeSemigroup.lift ρ v)
      rw [map_freeSemigroup_lift, map_freeSemigroup_lift]; exact hT _)
end Closure

end SatisfiesIdentity

/-- Multiplicative isomorphisms preserve and reflect semigroup identities. -/
theorem SatisfiesIdentity.mulEquiv_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    {u v : FreeSemigroup ℕ} :
    SatisfiesIdentity S u v ↔ SatisfiesIdentity T u v :=
  ⟨fun h ↦ h.of_surjective (e : S →ₙ* T) e.surjective,
    fun h ↦ h.of_injective (e : S →ₙ* T) e.injective⟩

/-- A subdirect product satisfies $u = v$ if and only if every factor satisfies $u = v$. -/
theorem IsSubdirectProduct.satisfiesIdentity_iff {S : Type u} [Semigroup S] {ι : Type w}
    {T : ι → Type v} [∀ i, Semigroup (T i)] (h : IsSubdirectProduct S T) {u v : FreeSemigroup ℕ} :
    SatisfiesIdentity S u v ↔ ∀ i : ι, SatisfiesIdentity (T i) u v := by
  obtain ⟨e, hinj, hsurj⟩ := h
  exact ⟨fun hS i ↦ hS.of_surjective ((Pi.evalMulHom T i).comp e) (hsurj i),
    fun hT ↦ (SatisfiesIdentity.pi hT).of_injective e hinj⟩
/-- A binary subdirect product satisfies $u = v$ if and only if both factors satisfy $u = v$. -/
theorem IsBinarySubdirectProduct.satisfiesIdentity_iff {S : Type u} {T₁ : Type v} {T₂ : Type w}
    [Semigroup S] [Semigroup T₁] [Semigroup T₂] (h : IsBinarySubdirectProduct S T₁ T₂)
    {u v : FreeSemigroup ℕ} :
    SatisfiesIdentity S u v ↔ SatisfiesIdentity T₁ u v ∧ SatisfiesIdentity T₂ u v := by
  obtain ⟨e, hinj, hs1, hs2⟩ := h
  exact ⟨fun hS ↦ ⟨hS.of_surjective ((MulHom.fst T₁ T₂).comp e) hs1,
      hS.of_surjective ((MulHom.snd T₁ T₂).comp e) hs2⟩,
    fun ⟨h1, h2⟩ ↦ (h1.prod h2).of_injective e hinj⟩

end Identities

end Semigroup

namespace Con

section FullyInvariant
variable {X : Type*}

/-- A congruence $c$ on `FreeSemigroup X` is *fully invariant* if every endomorphism
`FreeSemigroup.lift σ` preserves $c$. -/
def IsFullyInvariant (c : Con (FreeSemigroup X)) : Prop :=
  ∀ (σ : X → FreeSemigroup X) (u v : FreeSemigroup X),
    c u v → c (FreeSemigroup.lift σ u) (FreeSemigroup.lift σ v)
/-- Definitional unfolding of `Con.IsFullyInvariant`. -/
lemma isFullyInvariant_def (c : Con (FreeSemigroup X)) :
    c.IsFullyInvariant = (∀ (σ : X → FreeSemigroup X) (u v : FreeSemigroup X),
      c u v → c (FreeSemigroup.lift σ u) (FreeSemigroup.lift σ v)) := rfl
/-- Characterization of `Con.IsFullyInvariant`. -/
@[simp, grind =] theorem isFullyInvariant_iff {c : Con (FreeSemigroup X)} :
    c.IsFullyInvariant ↔ ∀ (σ : X → FreeSemigroup X) (u v : FreeSemigroup X),
      c u v → c (FreeSemigroup.lift σ u) (FreeSemigroup.lift σ v) := Iff.rfl
/-- The universal congruence `⊤` on `FreeSemigroup X` is fully invariant. -/
theorem isFullyInvariant_top : (⊤ : Con (FreeSemigroup X)).IsFullyInvariant := fun _ _ _ _ ↦ trivial
/-- The equality congruence `⊥` on `FreeSemigroup X` is fully invariant. -/
theorem isFullyInvariant_bot : (⊥ : Con (FreeSemigroup X)).IsFullyInvariant := fun _ _ _ h ↦ h ▸ rfl
/-- The infimum of any set of fully invariant congruences is fully invariant. -/
theorem isFullyInvariant_sInf {S : Set (Con (FreeSemigroup X))}
    (hS : ∀ c ∈ S, c.IsFullyInvariant) : (sInf S).IsFullyInvariant :=
  fun σ u v huv c hc ↦ hS c hc σ u v (huv c hc)
/-- The indexed infimum of fully invariant congruences is fully invariant. -/
theorem isFullyInvariant_iInf {ι : Sort*} {c : ι → Con (FreeSemigroup X)}
    (hc : ∀ i, (c i).IsFullyInvariant) : (⨅ i, c i).IsFullyInvariant :=
  isFullyInvariant_sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hc i
/-- The binary infimum of two fully invariant congruences is fully invariant. -/
theorem isFullyInvariant_inf {c d : Con (FreeSemigroup X)}
    (hc : c.IsFullyInvariant) (hd : d.IsFullyInvariant) : (c ⊓ d).IsFullyInvariant :=
  fun σ u v ⟨h1, h2⟩ ↦ ⟨hc σ u v h1, hd σ u v h2⟩

private lemma isFullyInvariant_conGen_of_closed {r : FreeSemigroup X → FreeSemigroup X → Prop}
    (hr : ∀ (σ : X → FreeSemigroup X) (u v : FreeSemigroup X),
      r u v → r (FreeSemigroup.lift σ u) (FreeSemigroup.lift σ v)) :
    (conGen r).IsFullyInvariant := fun σ u v huv ↦ by
  induction huv with
  | of a b h => exact ConGen.Rel.of _ _ (hr σ a b h)
  | refl _ => exact ConGen.Rel.refl _
  | symm _ ih => exact ConGen.Rel.symm ih
  | trans _ _ ih₁ ih₂ => exact ConGen.Rel.trans ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    rw [map_mul (FreeSemigroup.lift σ), map_mul (FreeSemigroup.lift σ)]
    exact ConGen.Rel.mul ih₁ ih₂

/-- The supremum of any set of fully invariant congruences is fully invariant. -/
theorem isFullyInvariant_sSup {S : Set (Con (FreeSemigroup X))}
    (hS : ∀ c ∈ S, c.IsFullyInvariant) : (sSup S).IsFullyInvariant := by
  rw [Con.sSup_eq_conGen]
  exact isFullyInvariant_conGen_of_closed fun σ u v ⟨c, hc, huv⟩ ↦ ⟨c, hc, hS c hc σ u v huv⟩
/-- The indexed supremum of fully invariant congruences is fully invariant. -/
theorem isFullyInvariant_iSup {ι : Sort*} {c : ι → Con (FreeSemigroup X)}
    (hc : ∀ i, (c i).IsFullyInvariant) : (⨆ i, c i).IsFullyInvariant :=
  isFullyInvariant_sSup fun _ ⟨i, hi⟩ ↦ hi ▸ hc i
/-- The binary supremum of two fully invariant congruences is fully invariant. -/
theorem isFullyInvariant_sup {c d : Con (FreeSemigroup X)}
    (hc : c.IsFullyInvariant) (hd : d.IsFullyInvariant) : (c ⊔ d).IsFullyInvariant := by
  rw [Con.sup_eq_conGen]
  exact isFullyInvariant_conGen_of_closed fun σ u v h ↦
    h.elim (fun h1 ↦ Or.inl (hc σ u v h1)) (fun h2 ↦ Or.inr (hd σ u v h2))

end FullyInvariant
end Con

namespace Semigroup

section BirkhoffCompleteness

/-- The equational theory of a semigroup $S$ as a congruence on `FreeSemigroup ℕ`. -/
def identityCon (S : Type*) [Semigroup S] : Con (FreeSemigroup ℕ) where
  r := SatisfiesIdentity S
  iseqv := ⟨SatisfiesIdentity.refl S, SatisfiesIdentity.symm, SatisfiesIdentity.trans⟩
  mul' := SatisfiesIdentity.mul
/-- Definitional unfolding of `Semigroup.identityCon`. -/
lemma identityCon_def (S : Type*) [Semigroup S] (u v : FreeSemigroup ℕ) :
    identityCon S u v = SatisfiesIdentity S u v := rfl
/-- Characterization of `Semigroup.identityCon`. -/
@[simp, grind =] theorem identityCon_iff {S : Type*} [Semigroup S] {u v : FreeSemigroup ℕ} :
    identityCon S u v ↔ SatisfiesIdentity S u v := Iff.rfl
/-- The identity congruence of any semigroup is fully invariant. -/
theorem isFullyInvariant_identityCon (S : Type*) [Semigroup S] :
    (identityCon S).IsFullyInvariant := fun σ _ _ h ↦ h.subst σ

/-- For any fully invariant congruence $c$ on `FreeSemigroup ℕ`, `c.Quotient` satisfies $u = v$
if and only if $c\,u\,v$. -/
theorem satisfiesIdentity_quotient_iff_of_isFullyInvariant {c : Con (FreeSemigroup ℕ)}
    (hc : c.IsFullyInvariant) {u v : FreeSemigroup ℕ} :
    SatisfiesIdentity c.Quotient u v ↔ c u v := by
  refine ⟨fun h ↦ ?_, fun h ρ ↦ ?_⟩
  · have heq := h (c.mkMulHom ∘ FreeSemigroup.of)
    rw [← map_freeSemigroup_lift, ← map_freeSemigroup_lift, freeSemigroup_lift_of_id,
      freeSemigroup_lift_of_id] at heq
    exact c.eq.mp heq
  · let σ : ℕ → FreeSemigroup ℕ := fun n ↦ (Quotient.mk''_surjective (ρ n)).choose
    have hσ : c.mkMulHom ∘ σ = ρ := funext fun n ↦ (Quotient.mk''_surjective (ρ n)).choose_spec
    rw [← hσ, ← map_freeSemigroup_lift, ← map_freeSemigroup_lift]
    exact c.eq.mpr (hc σ u v h)

/-- The smallest fully invariant congruence on `FreeSemigroup ℕ` containing $E$. -/
def fullyInvariantConGen (E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)) : Con (FreeSemigroup ℕ) :=
  sInf {c : Con (FreeSemigroup ℕ) | c.IsFullyInvariant ∧ ∀ p ∈ E, c p.1 p.2}
/-- Definitional unfolding of `Semigroup.fullyInvariantConGen`. -/
lemma fullyInvariantConGen_def (E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)) :
    fullyInvariantConGen E =
      sInf {c : Con (FreeSemigroup ℕ) | c.IsFullyInvariant ∧ ∀ p ∈ E, c p.1 p.2} := rfl
/-- `Semigroup.fullyInvariantConGen E` is a fully invariant congruence. -/
theorem isFullyInvariant_fullyInvariantConGen (E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)) :
    (fullyInvariantConGen E).IsFullyInvariant := Con.isFullyInvariant_sInf fun _ hc ↦ hc.1
/-- Every identity in $E$ belongs to `Semigroup.fullyInvariantConGen E`. -/
theorem le_fullyInvariantConGen {E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)}
    {p : FreeSemigroup ℕ × FreeSemigroup ℕ} (hp : p ∈ E) : fullyInvariantConGen E p.1 p.2 :=
  fun _ hc ↦ hc.2 p hp
/-- A fully invariant congruence $c$ lies above `fullyInvariantConGen E` iff it contains $E$. -/
theorem fullyInvariantConGen_le {E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)}
    {c : Con (FreeSemigroup ℕ)} (hc : c.IsFullyInvariant) :
    fullyInvariantConGen E ≤ c ↔ ∀ p ∈ E, c p.1 p.2 :=
  ⟨fun hle _ hp ↦ hle (le_fullyInvariantConGen hp), fun hE ↦ sInf_le ⟨hc, hE⟩⟩
/-- **Soundness of equational deduction** (universe-polymorphic): every semigroup `S : Type u`
satisfying all identities in $E$ satisfies all identities in `fullyInvariantConGen E`. -/
theorem satisfiesIdentity_of_fullyInvariantConGen {E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)}
    {S : Type u} [Semigroup S] (hS : ∀ p ∈ E, SatisfiesIdentity S p.1 p.2)
    {u v : FreeSemigroup ℕ} (huv : fullyInvariantConGen E u v) : SatisfiesIdentity S u v :=
  ((fullyInvariantConGen_le (isFullyInvariant_identityCon S)).mpr hS) huv
/-- **Birkhoff Completeness Theorem**: `fullyInvariantConGen E w₁ w₂` holds iff every semigroup
`S : Type u` satisfying all identities in $E$ satisfies $w₁ = w₂$. -/
theorem fullyInvariantConGen_iff_forall_satisfiesIdentity
    {E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)} {w₁ w₂ : FreeSemigroup ℕ} :
    fullyInvariantConGen E w₁ w₂ ↔
      ∀ (S : Type u) [Semigroup S],
        (∀ p ∈ E, SatisfiesIdentity S p.1 p.2) → SatisfiesIdentity S w₁ w₂ := by
  refine ⟨fun huv S _ hS ↦ satisfiesIdentity_of_fullyInvariantConGen hS huv, fun h ↦ ?_⟩
  have hfi := isFullyInvariant_fullyInvariantConGen E
  let e : ULift.{u, 0} (fullyInvariantConGen E).Quotient ≃* (fullyInvariantConGen E).Quotient :=
    MulEquiv.ulift
  exact (satisfiesIdentity_quotient_iff_of_isFullyInvariant hfi).mp <|
    (SatisfiesIdentity.mulEquiv_iff e).mp <|
      h (ULift.{u, 0} (fullyInvariantConGen E).Quotient) fun _ hp ↦
        (SatisfiesIdentity.mulEquiv_iff e).mpr
          ((satisfiesIdentity_quotient_iff_of_isFullyInvariant hfi).mpr
            (le_fullyInvariantConGen hp))

end BirkhoffCompleteness

/-! ### 2. The Complete Lattice `Semigroup.Variety` and Relatively Free Semigroups -/

/-- A variety of semigroups, represented canonically by its equational theory (a fully invariant
congruence on `FreeSemigroup ℕ`). -/
@[ext] structure Variety where
  /-- The equational theory (fully invariant congruence on `FreeSemigroup ℕ`) of the variety. -/
  theory : Con (FreeSemigroup ℕ)
  /-- Full invariance of the equational theory. -/
  isFullyInvariant : theory.IsFullyInvariant

namespace Variety

section MembershipAndClosure

/-- A semigroup $S$ belongs to a variety $V$ if $S$ satisfies every identity in `V.theory`. -/
def Mem (V : Variety) (S : Type*) [Semigroup S] : Prop :=
  ∀ u v, V.theory u v → SatisfiesIdentity S u v
/-- Definitional unfolding of `Semigroup.Variety.Mem`. -/
lemma mem_def (V : Variety) (S : Type*) [Semigroup S] :
    V.Mem S = (∀ u v, V.theory u v → SatisfiesIdentity S u v) := rfl
/-- Characterization of membership in a semigroup variety via its equational theory. -/
@[grind =] theorem mem_iff {V : Variety} {S : Type*} [Semigroup S] :
    V.Mem S ↔ ∀ u v, V.theory u v → SatisfiesIdentity S u v := Iff.rfl
/-- Membership `V.Mem S` is equivalent to `V.theory ≤ identityCon S`. -/
theorem mem_iff_theory_le_identityCon {V : Variety} {S : Type*} [Semigroup S] :
    V.Mem S ↔ V.theory ≤ identityCon S := Iff.rfl
/-- The quotient `V.theory.Quotient` belongs to $V$. -/
theorem mem_quotient_theory (V : Variety) : V.Mem V.theory.Quotient :=
  fun _ _ huv ↦ (satisfiesIdentity_quotient_iff_of_isFullyInvariant V.isFullyInvariant).mpr huv

namespace Mem

section Basic
variable {V : Variety} {S T : Type*} [Semigroup S] [Semigroup T]
/-- Every subsingleton semigroup belongs to every variety. -/
theorem of_subsingleton [Subsingleton S] : V.Mem S :=
  fun u v _ ↦ SatisfiesIdentity.of_subsingleton S u v
/-- Membership in a variety pulls back along injective semigroup homomorphisms. -/
theorem of_injective (hT : V.Mem T) (f : S →ₙ* T) (hf : Function.Injective f) : V.Mem S :=
  fun u v huv ↦ (hT u v huv).of_injective f hf
/-- Every subsemigroup of a semigroup in $V$ belongs to $V$. -/
theorem subsemigroup (hS : V.Mem S) (U : Subsemigroup S) : V.Mem U :=
  fun u v huv ↦ (hS u v huv).subsemigroup U
/-- Membership in a variety pushes forward along surjective semigroup homomorphisms. -/
theorem of_surjective (hS : V.Mem S) (f : S →ₙ* T) (hf : Function.Surjective f) : V.Mem T :=
  fun u v huv ↦ (hS u v huv).of_surjective f hf
/-- Every congruence quotient of a semigroup in $V$ belongs to $V$. -/
theorem quotient (hS : V.Mem S) (c : Con S) : V.Mem c.Quotient :=
  fun u v huv ↦ (hS u v huv).quotient c
/-- Membership in a variety is preserved under arbitrary indexed direct products. -/
theorem pi {ι : Type*} {F : ι → Type*} [∀ i, Semigroup (F i)] (hF : ∀ i, V.Mem (F i)) :
    V.Mem (∀ i, F i) := fun u v huv ↦ SatisfiesIdentity.pi fun i ↦ hF i u v huv
/-- Membership in a variety is preserved under binary direct products. -/
theorem prod (hS : V.Mem S) (hT : V.Mem T) : V.Mem (S × T) :=
  fun u v huv ↦ (hS u v huv).prod (hT u v huv)
/-- Multiplicatively isomorphic semigroups belong to the same varieties. -/
theorem iff_of_mulEquiv (e : S ≃* T) : V.Mem S ↔ V.Mem T :=
  ⟨fun h ↦ h.of_surjective (e : S →ₙ* T) e.surjective,
    fun h ↦ h.of_injective (e : S →ₙ* T) e.injective⟩
end Basic

/-- A subdirect product of semigroups in $V$ belongs to $V$. -/
theorem of_isSubdirectProduct {V : Variety} {S : Type u} [Semigroup S] {ι : Type w} {F : ι → Type v}
    [∀ i, Semigroup (F i)] (h : IsSubdirectProduct S F) (hF : ∀ i, V.Mem (F i)) : V.Mem S :=
  fun u v huv ↦ h.satisfiesIdentity_iff.mpr fun i ↦ hF i u v huv
/-- A binary subdirect product of two semigroups in $V$ belongs to $V$. -/
theorem of_isBinarySubdirectProduct {V : Variety} {S : Type u} {T₁ : Type v} {T₂ : Type w}
    [Semigroup S] [Semigroup T₁] [Semigroup T₂] (h : IsBinarySubdirectProduct S T₁ T₂)
    (h₁ : V.Mem T₁) (h₂ : V.Mem T₂) : V.Mem S :=
  fun u v huv ↦ h.satisfiesIdentity_iff.mpr ⟨h₁ u v huv, h₂ u v huv⟩

end Mem
end MembershipAndClosure

section CompleteLattice

/-- Complete lattice structure on `Semigroup.Variety`, ordered by $V \le W \iff
W.\mathrm{theory} \le V.\mathrm{theory}$. -/
instance instCompleteLattice : CompleteLattice Variety where
  le V W := W.theory ≤ V.theory
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := Variety.ext (le_antisymm h₂ h₁)
  sup V W := ⟨V.theory ⊓ W.theory, Con.isFullyInvariant_inf V.isFullyInvariant W.isFullyInvariant⟩
  le_sup_left _ _ := inf_le_left
  le_sup_right _ _ := inf_le_right
  sup_le _ _ _ h₁ h₂ := le_inf h₁ h₂
  inf V W := ⟨V.theory ⊔ W.theory, Con.isFullyInvariant_sup V.isFullyInvariant W.isFullyInvariant⟩
  inf_le_left _ _ := le_sup_left
  inf_le_right _ _ := le_sup_right
  le_inf _ _ _ h₁ h₂ := sup_le h₁ h₂
  sSup S := ⟨⨅ V ∈ S, V.theory,
    Con.isFullyInvariant_iInf fun V ↦ Con.isFullyInvariant_iInf fun _ ↦ V.isFullyInvariant⟩
  isLUB_sSup S :=
    ⟨fun _ hV ↦ biInf_le (fun W : Variety ↦ W.theory) hV,
     fun _ h ↦ show _ ≤ ⨅ V ∈ S, V.theory from le_iInf₂ fun _ hV ↦ h hV⟩
  sInf S := ⟨⨆ V ∈ S, V.theory,
    Con.isFullyInvariant_iSup fun V ↦ Con.isFullyInvariant_iSup fun _ ↦ V.isFullyInvariant⟩
  isGLB_sInf S :=
    ⟨fun _ hV ↦ le_biSup (fun W : Variety ↦ W.theory) hV,
     fun _ h ↦ show (⨆ V ∈ S, V.theory) ≤ _ from iSup₂_le fun _ hV ↦ h hV⟩
  top := ⟨⊥, Con.isFullyInvariant_bot⟩
  le_top _ := bot_le
  bot := ⟨⊤, Con.isFullyInvariant_top⟩
  bot_le _ := le_top

/-- Order on `Semigroup.Variety` is reverse inclusion of equational theories. -/
theorem le_iff_theory_le {V W : Variety} : V ≤ W ↔ W.theory ≤ V.theory := Iff.rfl
/-- The equational theory of `⊥ : Variety` is the universal congruence `⊤`. -/
@[simp, grind =] theorem theory_bot : (⊥ : Variety).theory = ⊤ := rfl
/-- The equational theory of `⊤ : Variety` is the equality congruence `⊥`. -/
@[simp, grind =] theorem theory_top : (⊤ : Variety).theory = ⊥ := rfl
/-- The equational theory of $V \sqcup W$ is `V.theory ⊓ W.theory`. -/
theorem theory_sup (V W : Variety) : (V ⊔ W).theory = V.theory ⊓ W.theory := rfl
/-- Characterization of identities in a join $V \sqcup W$. -/
@[simp, grind =] theorem theory_sup_iff {V W : Variety} {u v : FreeSemigroup ℕ} :
    (V ⊔ W).theory u v ↔ V.theory u v ∧ W.theory u v := Iff.rfl
/-- The equational theory of $V \sqcap W$ is `V.theory ⊔ W.theory`. -/
theorem theory_inf (V W : Variety) : (V ⊓ W).theory = V.theory ⊔ W.theory := rfl
/-- The equational theory of $V \sqcap W$ equals `fullyInvariantConGen (V.theory ∪ W.theory)`. -/
theorem theory_inf_eq_fullyInvariantConGen (V W : Variety) :
    (V ⊓ W).theory = fullyInvariantConGen ({p | V.theory p.1 p.2} ∪ {p | W.theory p.1 p.2}) :=
  le_antisymm
    (sup_le (fun u v h ↦ le_fullyInvariantConGen (p := (u, v)) (Or.inl h))
      (fun u v h ↦ le_fullyInvariantConGen (p := (u, v)) (Or.inr h)))
    ((fullyInvariantConGen_le (V ⊓ W).isFullyInvariant).mpr fun ⟨_, _⟩ h ↦
      h.elim (fun h1 ↦ (le_sup_left : V.theory ≤ V.theory ⊔ W.theory) h1)
        (fun h2 ↦ (le_sup_right : W.theory ≤ V.theory ⊔ W.theory) h2))
/-- The equational theory of `sSup S` is `⨅ V ∈ S, V.theory`. -/
theorem theory_sSup (S : Set Variety) : (sSup S).theory = ⨅ V ∈ S, V.theory := rfl
/-- The equational theory of `sInf S` is `⨆ V ∈ S, V.theory`. -/
theorem theory_sInf (S : Set Variety) : (sInf S).theory = ⨆ V ∈ S, V.theory := rfl
/-- Membership in varieties is monotone with respect to `≤`. -/
theorem Mem.mono {V W : Variety} (h : V ≤ W) {S : Type*} [Semigroup S] (hS : V.Mem S) :
    W.Mem S := fun u v huv ↦ hS u v (h huv)
/-- Semantic characterization of variety inclusion: $V \le W$ iff every semigroup in $V$ in universe
`u` lies in $W$. -/
theorem le_iff_mem {V W : Variety} :
    V ≤ W ↔ ∀ (S : Type u) [Semigroup S], V.Mem S → W.Mem S := by
  refine ⟨fun h _ _ hS ↦ hS.mono h, fun h w₁ w₂ hw ↦ ?_⟩
  let e : ULift.{u, 0} V.theory.Quotient ≃* V.theory.Quotient := MulEquiv.ulift
  have hQ : V.Mem (ULift.{u, 0} V.theory.Quotient) :=
    (Mem.iff_of_mulEquiv e).mpr V.mem_quotient_theory
  exact (satisfiesIdentity_quotient_iff_of_isFullyInvariant V.isFullyInvariant).mp
    ((SatisfiesIdentity.mulEquiv_iff e).mp (h (ULift.{u, 0} V.theory.Quotient) hQ w₁ w₂ hw))
/-- Two varieties containing the same semigroups in universe `u` are equal. -/
theorem ext_mem {V W : Variety} (h : ∀ (S : Type u) [Semigroup S], V.Mem S ↔ W.Mem S) : V = W :=
  le_antisymm (le_iff_mem.{u}.mpr fun S _ hS ↦ (h S).mp hS)
    (le_iff_mem.{u}.mpr fun S _ hS ↦ (h S).mpr hS)
/-- A semigroup belongs to $V \sqcap W$ if and only if it belongs to both $V$ and $W$. -/
@[simp, grind =] theorem mem_inf_iff {V W : Variety} {S : Type*} [Semigroup S] :
    (V ⊓ W).Mem S ↔ V.Mem S ∧ W.Mem S := by
  rw [mem_iff_theory_le_identityCon, mem_iff_theory_le_identityCon, mem_iff_theory_le_identityCon,
    theory_inf, sup_le_iff]
/-- A binary subdirect product of a semigroup in $V$ and one in $W$ belongs to $V \sqcup W$. -/
theorem mem_sup_of_isBinarySubdirectProduct {V W : Variety} {S : Type u} {T₁ : Type v} {T₂ : Type w}
    [Semigroup S] [Semigroup T₁] [Semigroup T₂] (h : IsBinarySubdirectProduct S T₁ T₂)
    (h₁ : V.Mem T₁) (h₂ : W.Mem T₂) : (V ⊔ W).Mem S :=
  Mem.of_isBinarySubdirectProduct h (h₁.mono le_sup_left) (h₂.mono le_sup_right)
/-- A semigroup belongs to `⊥ : Variety` if and only if it is a `Subsingleton`. -/
@[simp, grind =] theorem mem_bot_iff {S : Type*} [Semigroup S] :
    (⊥ : Variety).Mem S ↔ Subsingleton S := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ Mem.of_subsingleton⟩
  have hxy := h (FreeSemigroup.of 0) (FreeSemigroup.of 1) trivial (fun n ↦ if n = 0 then x else y)
  simpa only [FreeSemigroup.lift_of, ite_true, Nat.one_ne_zero, ite_false] using hxy
/-- Every semigroup belongs to `⊤ : Variety`. -/
@[simp, grind .] theorem mem_top (S : Type*) [Semigroup S] : (⊤ : Variety).Mem S :=
  fun _ _ huv _ ↦ huv ▸ rfl
/-- A variety equals `⊥` iff its equational theory identifies `FreeSemigroup.of 0` and `of 1`. -/
theorem eq_bot_iff_theory_of_zero_one {V : Variety} :
    V = ⊥ ↔ V.theory (FreeSemigroup.of 0) (FreeSemigroup.of 1) := by
  refine ⟨fun h ↦ h ▸ trivial, fun h01 ↦ le_antisymm (fun u v _ ↦ ?_) bot_le⟩
  let σ : ℕ → FreeSemigroup ℕ := fun n ↦ if n = 0 then u else v
  simpa only [σ, FreeSemigroup.lift_of, ite_true, Nat.one_ne_zero, ite_false] using
    V.isFullyInvariant σ (FreeSemigroup.of 0) (FreeSemigroup.of 1) h01

end CompleteLattice

section Constructors

/-- The variety defined by a set of semigroup identities $E$. -/
def ofIdentities (E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)) : Variety :=
  ⟨fullyInvariantConGen E, isFullyInvariant_fullyInvariantConGen E⟩
/-- Definitional unfolding of `Semigroup.Variety.ofIdentities`. -/
lemma ofIdentities_def (E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)) :
    ofIdentities E = ⟨fullyInvariantConGen E, isFullyInvariant_fullyInvariantConGen E⟩ := rfl
/-- The equational theory of `ofIdentities E` is `fullyInvariantConGen E`. -/
theorem ofIdentities_theory (E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)) :
    (ofIdentities E).theory = fullyInvariantConGen E := rfl
/-- A semigroup belongs to `ofIdentities E` iff it satisfies every identity in $E$. -/
@[simp, grind =] theorem mem_ofIdentities_iff {E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)}
    {S : Type*} [Semigroup S] : (ofIdentities E).Mem S ↔ ∀ p ∈ E, SatisfiesIdentity S p.1 p.2 :=
  fullyInvariantConGen_le (isFullyInvariant_identityCon S)
/-- A variety $V$ lies below `ofIdentities E` iff `V.theory` contains every identity in $E$. -/
theorem le_ofIdentities_iff {V : Variety} {E : Set (FreeSemigroup ℕ × FreeSemigroup ℕ)} :
    V ≤ ofIdentities E ↔ ∀ p ∈ E, V.theory p.1 p.2 :=
  fullyInvariantConGen_le V.isFullyInvariant

/-- The variety generated by a single semigroup $S$, with equational theory `identityCon S`. -/
def ofSemigroup (S : Type*) [Semigroup S] : Variety :=
  ⟨identityCon S, isFullyInvariant_identityCon S⟩
/-- Definitional unfolding of `Semigroup.Variety.ofSemigroup`. -/
lemma ofSemigroup_def (S : Type*) [Semigroup S] :
    ofSemigroup S = ⟨identityCon S, isFullyInvariant_identityCon S⟩ := rfl
/-- An identity holds in `(ofSemigroup S).theory` iff $S$ satisfies it. -/
@[simp, grind =] theorem ofSemigroup_theory_iff {S : Type*} [Semigroup S] {u v : FreeSemigroup ℕ} :
    (ofSemigroup S).theory u v ↔ SatisfiesIdentity S u v := Iff.rfl
/-- Every semigroup belongs to the variety it generates. -/
theorem mem_ofSemigroup_self (S : Type*) [Semigroup S] : (ofSemigroup S).Mem S := fun _ _ h ↦ h
/-- The variety generated by $S$ lies below $V$ if and only if $S$ belongs to $V$. -/
@[simp, grind =] theorem ofSemigroup_le_iff {S : Type*} [Semigroup S] {V : Variety} :
    ofSemigroup S ≤ V ↔ V.Mem S := Iff.rfl

end Constructors

section RelativelyFree

/-- The least congruence on `FreeSemigroup X` whose quotient belongs to $V$. -/
def freeCon (V : Variety) (X : Type u) : Con (FreeSemigroup X) :=
  sInf {c : Con (FreeSemigroup X) | V.Mem c.Quotient}
/-- Definitional unfolding of `Semigroup.Variety.freeCon`. -/
lemma freeCon_def (V : Variety) (X : Type u) :
    V.freeCon X = sInf {c : Con (FreeSemigroup X) | V.Mem c.Quotient} := rfl
/-- Every congruence on `FreeSemigroup X` with quotient in $V$ lies above `V.freeCon X`. -/
theorem freeCon_le_of_mem {V : Variety} {X : Type u} {c : Con (FreeSemigroup X)}
    (hc : V.Mem c.Quotient) : V.freeCon X ≤ c := sInf_le hc

/-- The relatively free semigroup in the variety $V$ on generating set $X$. -/
def Free (V : Variety) (X : Type u) : Type u := (V.freeCon X).Quotient
/-- Definitional unfolding of `Semigroup.Variety.Free`. -/
lemma Free.def_eq (V : Variety) (X : Type u) : V.Free X = (V.freeCon X).Quotient := rfl
/-- Semigroup structure on `Semigroup.Variety.Free V X`. -/
instance Free.instSemigroup (V : Variety) (X : Type u) : Semigroup (V.Free X) :=
  inferInstanceAs (Semigroup (V.freeCon X).Quotient)
/-- Canonical quotient homomorphism `FreeSemigroup X →ₙ* V.Free X`. -/
def Free.mk (V : Variety) {X : Type u} : FreeSemigroup X →ₙ* V.Free X := (V.freeCon X).mkMulHom
/-- Definitional unfolding of `Semigroup.Variety.Free.mk`. -/
lemma Free.mk_def (V : Variety) {X : Type u} : Free.mk V (X := X) = (V.freeCon X).mkMulHom := rfl
/-- Canonical generator map `X → V.Free X`. -/
def Free.of (V : Variety) {X : Type u} (x : X) : V.Free X := Free.mk V (FreeSemigroup.of x)
/-- Definitional unfolding of `Semigroup.Variety.Free.of`. -/
lemma Free.of_def (V : Variety) {X : Type u} (x : X) :
    Free.of V x = Free.mk V (FreeSemigroup.of x) := rfl
/-- Evaluating `Free.mk V` on `FreeSemigroup.of x` yields `Free.of V x`. -/
@[simp, grind =] lemma Free.mk_of (V : Variety) {X : Type u} (x : X) :
    Free.mk V (FreeSemigroup.of x) = Free.of V x := rfl
/-- Induction principle for `V.Free X` via `Free.mk V`. -/
@[induction_eliminator]
protected theorem Free.inductionOn {V : Variety} {X : Type u} {C : V.Free X → Prop}
    (q : V.Free X) (h : ∀ w : FreeSemigroup X, C (Free.mk V w)) : C q := Quotient.ind h q
/-- Two semigroup homomorphisms out of `V.Free X` agree iff they agree on all generators. -/
@[ext] theorem Free.hom_ext {V : Variety} {X : Type u} {S : Type v} [Semigroup S]
    {φ ψ : V.Free X →ₙ* S} (h : ∀ x : X, φ (Free.of V x) = ψ (Free.of V x)) : φ = ψ := by
  have hcomp : φ.comp (Free.mk V) = ψ.comp (Free.mk V) := FreeSemigroup.hom_ext (funext h)
  ext q; induction q using Free.inductionOn with | h w => exact DFunLike.congr_fun hcomp w
/-- The relatively free semigroup `V.Free X` belongs to the variety $V$. -/
theorem mem_free (V : Variety) (X : Type u) : V.Mem (V.Free X) := by
  let ι : Type u := {c : Con (FreeSemigroup X) // V.Mem c.Quotient}
  let e : V.Free X →ₙ* ∀ i : ι, i.1.Quotient :=
    { toFun := fun q ↦ Con.liftOn q (fun w i ↦ (w : i.1.Quotient)) fun _ _ hab ↦
        funext fun i ↦ i.1.eq.mpr (hab i.1 i.2)
      map_mul' := fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun _ _ ↦ rfl }
  exact (Mem.pi fun i : ι ↦ i.2).of_injective e fun q₁ q₂ h ↦
    Quotient.inductionOn₂' q₁ q₂ (fun _ _ h' ↦ (V.freeCon X).eq.mpr fun c hc ↦
      c.eq.mp (congrFun h' ⟨c, hc⟩)) h
/-- On countable generators `ℕ`, `V.freeCon ℕ` coincides with `V.theory`. -/
theorem freeCon_nat_eq_theory (V : Variety) : V.freeCon ℕ = V.theory := by
  refine le_antisymm (freeCon_le_of_mem V.mem_quotient_theory) fun u v huv ↦ ?_
  have heq := V.mem_free ℕ u v huv (Free.of V)
  change FreeSemigroup.lift (Free.mk V ∘ FreeSemigroup.of) u =
    FreeSemigroup.lift (Free.mk V ∘ FreeSemigroup.of) v at heq
  rw [← map_freeSemigroup_lift, ← map_freeSemigroup_lift, freeSemigroup_lift_of_id,
    freeSemigroup_lift_of_id] at heq
  exact (V.freeCon ℕ).eq.mp heq
/-- For any $S$ in $V$ and $f : X \to S$, `V.freeCon X` lies below `Con.ker (FreeSemigroup.lift f)`.
-/
theorem freeCon_le_ker_lift {V : Variety} {X : Type u} {S : Type v} [Semigroup S]
    (hS : V.Mem S) (f : X → S) : V.freeCon X ≤ Con.ker (FreeSemigroup.lift f) := by
  refine freeCon_le_of_mem ?_
  let c := Con.ker (FreeSemigroup.lift f)
  let ι : c.Quotient →ₙ* S :=
    ⟨fun q ↦ Con.liftOn q (FreeSemigroup.lift f) fun _ _ h ↦ h,
     fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun w₁ w₂ ↦ map_mul (FreeSemigroup.lift f) w₁ w₂⟩
  exact hS.of_injective ι fun q₁ q₂ h ↦ Quotient.inductionOn₂' q₁ q₂ (fun _ _ h' ↦ c.eq.mpr h') h
/-- Universal lift of a generator map $f : X \to S$ into any semigroup $S$ belonging to $V$. -/
def Free.lift {V : Variety} {X : Type u} {S : Type v} [Semigroup S]
    (hS : V.Mem S) (f : X → S) : V.Free X →ₙ* S where
  toFun q := Con.liftOn q (FreeSemigroup.lift f) fun _ _ hab ↦ freeCon_le_ker_lift hS f hab
  map_mul' q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun w₁ w₂ ↦ map_mul (FreeSemigroup.lift f) w₁ w₂
/-- Evaluation of `Free.lift hS f` on a word class `Free.mk V w`. -/
lemma Free.lift_mk {V : Variety} {X : Type u} {S : Type v} [Semigroup S]
    (hS : V.Mem S) (f : X → S) (w : FreeSemigroup X) :
    Free.lift hS f (Free.mk V w) = FreeSemigroup.lift f w := rfl
/-- Evaluation of `Free.lift hS f` on a generator `Free.of V x`. -/
@[simp, grind =] theorem Free.lift_of {V : Variety} {X : Type u} {S : Type v} [Semigroup S]
    (hS : V.Mem S) (f : X → S) (x : X) : Free.lift hS f (Free.of V x) = f x := rfl
/-- Uniqueness of the universal factorization through `Semigroup.Variety.Free.lift`. -/
theorem Free.lift_unique {V : Variety} {X : Type u} {S : Type v} [Semigroup S]
    (hS : V.Mem S) (f : X → S) (g : V.Free X →ₙ* S) (hg : ∀ x : X, g (Free.of V x) = f x) :
    g = Free.lift hS f := Free.hom_ext fun x ↦ by rw [hg, Free.lift_of]
/-- Universal bijection `(V.Free X →ₙ* S) ≃ (X → S)` for any semigroup $S$ in $V$. -/
def Free.liftEquiv {V : Variety} {X : Type u} {S : Type v} [Semigroup S] (hS : V.Mem S) :
    (V.Free X →ₙ* S) ≃ (X → S) :=
  ⟨fun φ x ↦ φ (Free.of V x), Free.lift hS, fun _ ↦ Free.hom_ext fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Forward evaluation of `Semigroup.Variety.Free.liftEquiv`. -/
@[simp, grind =] lemma Free.liftEquiv_apply {V : Variety} {X : Type u} {S : Type v} [Semigroup S]
    (hS : V.Mem S) (φ : V.Free X →ₙ* S) (x : X) : Free.liftEquiv hS φ x = φ (Free.of V x) := rfl
/-- Inverse evaluation of `Semigroup.Variety.Free.liftEquiv`. -/
@[simp, grind =] lemma Free.liftEquiv_symm_apply {V : Variety} {X : Type u} {S : Type v}
    [Semigroup S] (hS : V.Mem S) (f : X → S) : (Free.liftEquiv hS).symm f = Free.lift hS f := rfl

end RelativelyFree

/-! ### 3. Canonical Semigroup Varieties and Kalicki–Scott Atoms -/

section CanonicalVarieties

private lemma exists_mul_of_two_le_length {X : Type*} {w : FreeSemigroup X} (hw : 2 ≤ w.length) :
    ∃ a b : FreeSemigroup X, w = a * b := by
  rcases w with ⟨hd, _ | ⟨hd₂, tl₂⟩⟩
  · simp [FreeSemigroup.length] at hw
  · exact ⟨FreeSemigroup.of hd, ⟨hd₂, tl₂⟩, rfl⟩

private lemma eq_of_of_length_lt_two {X : Type*} {w : FreeSemigroup X} (hw : w.length < 2) :
    w = FreeSemigroup.of w.head := by
  rcases w with ⟨hd, _ | ⟨_, _⟩⟩
  · rfl
  · simp [FreeSemigroup.length] at hw

private lemma firstLetter_lift {X Y : Type*} (σ : X → FreeSemigroup Y) (w : FreeSemigroup X) :
    (FreeSemigroup.lift σ w).firstLetter = (σ w.firstLetter).firstLetter := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ _ =>
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.firstLetter_mul,
      FreeSemigroup.firstLetter_mul, FreeSemigroup.firstLetter_of]

private lemma lastLetter_lift {X Y : Type*} (σ : X → FreeSemigroup Y) (w : FreeSemigroup X) :
    (FreeSemigroup.lift σ w).lastLetter = (σ w.lastLetter).lastLetter := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy =>
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lastLetter_mul,
      FreeSemigroup.lastLetter_mul, ihy]

private lemma mem_toList_lift_iff {X Y : Type*} (σ : X → FreeSemigroup Y) (w : FreeSemigroup X)
    {n : Y} : n ∈ (FreeSemigroup.lift σ w).toList ↔ ∃ k ∈ w.toList, n ∈ (σ k).toList := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp
  | ih2 x y _ ihy =>
    simp only [map_mul, FreeSemigroup.lift_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_of,
      List.mem_append, List.mem_singleton, ihy]
    exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨x, Or.inl rfl, hx⟩) fun ⟨k, hk, hn⟩ ↦ ⟨k, Or.inr hk, hn⟩,
      fun ⟨k, hk, hn⟩ ↦ hk.elim (fun hkx ↦ Or.inl (hkx ▸ hn)) fun hky ↦ Or.inr ⟨k, hky, hn⟩⟩

private lemma sat_eq_iff_2 {S : Type*} [Semigroup S] (f g : S → S → S) {u v : FreeSemigroup ℕ}
    (hu : ∀ ρ : ℕ → S, FreeSemigroup.lift ρ u = f (ρ 0) (ρ 1))
    (hv : ∀ ρ : ℕ → S, FreeSemigroup.lift ρ v = g (ρ 0) (ρ 1)) :
    SatisfiesIdentity S u v ↔ ∀ a b : S, f a b = g a b :=
  ⟨fun h a b ↦ by
    have := h (fun n ↦ if n = 0 then a else b)
    simpa only [hu, hv, ite_true, Nat.one_ne_zero, ite_false] using this,
   fun h ρ ↦ by rw [hu, hv]; exact h _ _⟩

private lemma satisfiesIdentity_band_iff {S : Type*} [Semigroup S] :
    SatisfiesIdentity S (FreeSemigroup.of 0 * FreeSemigroup.of 0) (FreeSemigroup.of 0) ↔
      IsBand S :=
  ⟨fun h a ↦ by simpa only [map_mul, FreeSemigroup.lift_of] using h (fun _ ↦ a),
   fun h ρ ↦ by simp only [map_mul, FreeSemigroup.lift_of]; exact h _⟩

private def eqFnCon {α : Type*} (f : FreeSemigroup ℕ → α)
    (hmul : ∀ {a₁ b₁ a₂ b₂}, f a₁ = f b₁ → f a₂ = f b₂ → f (a₁ * a₂) = f (b₁ * b₂)) :
    Con (FreeSemigroup ℕ) :=
  ⟨⟨fun a b ↦ f a = f b, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩, hmul⟩

/-- The variety $\mathbf{ZM}$ of null (zero) semigroups, defined by $x_0 x_1 = x_2 x_3$. -/
def zeroSemigroup : Variety :=
  ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 2 * FreeSemigroup.of 3)}
/-- Definitional unfolding of `Semigroup.Variety.zeroSemigroup`. -/
lemma zeroSemigroup_def :
    zeroSemigroup = ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 1,
      FreeSemigroup.of 2 * FreeSemigroup.of 3)} := rfl
/-- A nonempty semigroup belongs to `zeroSemigroup` if and only if it is a null semigroup. -/
@[simp, grind =] theorem mem_zeroSemigroup_iff {S : Type*} [Semigroup S] [Nonempty S] :
    zeroSemigroup.Mem S ↔ IsNullSemigroup S := by
  rw [zeroSemigroup_def, mem_ofIdentities_iff, Set.forall_mem_singleton, satisfiesIdentity_iff,
    isNullSemigroup_iff_mul_eq_mul]
  refine ⟨fun h a b c d ↦ ?_, fun h ρ ↦ by simp only [map_mul, FreeSemigroup.lift_of]; exact h ..⟩
  let ρ : ℕ → S | 0 => a | 1 => b | 2 => c | _ => d
  simpa only [ρ, map_mul, FreeSemigroup.lift_of] using h ρ
/-- Exact equational theory of $\mathbf{ZM}$: $u = v$ or both words have length at least $2$. -/
@[simp, grind =] theorem zeroSemigroup_theory_iff {u v : FreeSemigroup ℕ} :
    zeroSemigroup.theory u v ↔ u = v ∨ (2 ≤ u.length ∧ 2 ≤ v.length) := by
  refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
  · let c : Con (FreeSemigroup ℕ) :=
      ⟨⟨fun a b ↦ a = b ∨ (2 ≤ a.length ∧ 2 ≤ b.length),
        ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ Or.inl e.symm) fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩,
         fun h₁ h₂ ↦ h₁.elim (fun e ↦ e ▸ h₂) fun ⟨ha, _⟩ ↦
           h₂.elim (fun e ↦ e ▸ h₁) fun ⟨_, hc⟩ ↦ Or.inr ⟨ha, hc⟩⟩⟩,
       fun _ _ ↦ Or.inr ⟨freeSemigroup_length_mul_ge_two _ _, freeSemigroup_length_mul_ge_two _ _⟩⟩
    have hfi : c.IsFullyInvariant := fun σ a b hab ↦ hab.elim (fun e ↦ Or.inl (e ▸ rfl))
      fun ⟨ha, hb⟩ ↦ Or.inr ⟨ha.trans (freeSemigroup_length_lift_ge σ a),
        hb.trans (freeSemigroup_length_lift_ge σ b)⟩
    exact ((fullyInvariantConGen_le hfi).mpr fun p hp ↦ by
      rw [Set.mem_singleton_iff] at hp; subst hp; exact Or.inr ⟨by simp, by simp⟩) huv
  · rcases h with rfl | ⟨hu, hv⟩
    · exact zeroSemigroup.theory.refl u
    · obtain ⟨u₁, u₂, rfl⟩ := exists_mul_of_two_le_length hu
      obtain ⟨v₁, v₂, rfl⟩ := exists_mul_of_two_le_length hv
      let σ : ℕ → FreeSemigroup ℕ | 0 => u₁ | 1 => u₂ | 2 => v₁ | _ => v₂
      simpa only [σ, map_mul, FreeSemigroup.lift_of] using zeroSemigroup.isFullyInvariant σ _ _
        (le_fullyInvariantConGen (Set.mem_singleton _))

/-- The variety $\mathbf{LZ}$ of left-zero semigroups, defined by $x_0 x_1 = x_0$. -/
def leftZero : Variety :=
  ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 0)}
/-- Definitional unfolding of `Semigroup.Variety.leftZero`. -/
lemma leftZero_def :
    leftZero = ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 0)} := rfl
/-- A semigroup belongs to `leftZero` if and only if it is a left-zero semigroup. -/
@[simp, grind =] theorem mem_leftZero_iff {S : Type*} [Semigroup S] :
    leftZero.Mem S ↔ IsLeftZeroSemigroup S := by
  rw [leftZero_def, mem_ofIdentities_iff, Set.forall_mem_singleton, isLeftZeroSemigroup_iff]
  exact sat_eq_iff_2 (· * ·) (fun a _ ↦ a) (fun _ ↦ by simp) (fun _ ↦ rfl)
/-- Exact equational theory of $\mathbf{LZ}$: $u$ and $v$ have the same first letter. -/
@[simp, grind =] theorem leftZero_theory_iff {u v : FreeSemigroup ℕ} :
    leftZero.theory u v ↔ u.firstLetter = v.firstLetter := by
  refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
  · let c := eqFnCon FreeSemigroup.firstLetter fun h₁ _ ↦ h₁
    have hfi : c.IsFullyInvariant := fun σ a b hab ↦ by
      change (FreeSemigroup.lift σ a).firstLetter = (FreeSemigroup.lift σ b).firstLetter
      rw [firstLetter_lift, firstLetter_lift, hab]
    exact ((fullyInvariantConGen_le hfi).mpr fun p hp ↦ by
      rw [Set.mem_singleton_iff] at hp; subst hp; rfl) huv
  · have hred : ∀ w : FreeSemigroup ℕ, leftZero.theory w (FreeSemigroup.of w.firstLetter) := by
      rintro ⟨hd, _ | ⟨hd₂, tl₂⟩⟩
      · exact leftZero.theory.refl _
      · let σ : ℕ → FreeSemigroup ℕ | 0 => FreeSemigroup.of hd | _ => ⟨hd₂, tl₂⟩
        have hs := leftZero.isFullyInvariant σ _ _ (le_fullyInvariantConGen (Set.mem_singleton _))
        simp only [σ, map_mul, FreeSemigroup.lift_of] at hs
        exact hs
    exact leftZero.theory.trans (hred u) (h ▸ leftZero.theory.symm (hred v))

/-- The variety $\mathbf{RZ}$ of right-zero semigroups, defined by $x_0 x_1 = x_1$. -/
def rightZero : Variety :=
  ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 1)}
/-- Definitional unfolding of `Semigroup.Variety.rightZero`. -/
lemma rightZero_def :
    rightZero = ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 1)} := rfl
/-- A semigroup belongs to `rightZero` if and only if it is a right-zero semigroup. -/
@[simp, grind =] theorem mem_rightZero_iff {S : Type*} [Semigroup S] :
    rightZero.Mem S ↔ IsRightZeroSemigroup S := by
  rw [rightZero_def, mem_ofIdentities_iff, Set.forall_mem_singleton, isRightZeroSemigroup_iff]
  exact sat_eq_iff_2 (· * ·) (fun _ b ↦ b) (fun _ ↦ by simp) (fun _ ↦ rfl)
/-- Exact equational theory of $\mathbf{RZ}$: $u$ and $v$ have the same last letter. -/
@[simp, grind =] theorem rightZero_theory_iff {u v : FreeSemigroup ℕ} :
    rightZero.theory u v ↔ u.lastLetter = v.lastLetter := by
  refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
  · let c := eqFnCon FreeSemigroup.lastLetter fun _ h₂ ↦ by
      simpa only [FreeSemigroup.lastLetter_mul] using h₂
    have hfi : c.IsFullyInvariant := fun σ a b hab ↦ by
      change (FreeSemigroup.lift σ a).lastLetter = (FreeSemigroup.lift σ b).lastLetter
      rw [lastLetter_lift, lastLetter_lift, hab]
    exact ((fullyInvariantConGen_le hfi).mpr fun p hp ↦ by
      rw [Set.mem_singleton_iff] at hp; subst hp; rfl) huv
  · have hred : ∀ w : FreeSemigroup ℕ, rightZero.theory w (FreeSemigroup.of w.lastLetter) := fun w ↦
      FreeSemigroup.recOnMul w (fun _ ↦ rightZero.theory.refl _) fun x y _ ihy ↦ by
        let σ : ℕ → FreeSemigroup ℕ | 0 => FreeSemigroup.of x | _ => y
        have hstep : rightZero.theory (FreeSemigroup.of x * y) y := by
          simpa only [σ, map_mul, FreeSemigroup.lift_of] using rightZero.isFullyInvariant σ _ _
            (le_fullyInvariantConGen (Set.mem_singleton _))
        rw [FreeSemigroup.lastLetter_mul]; exact rightZero.theory.trans hstep ihy
    exact rightZero.theory.trans (hred u) (h ▸ rightZero.theory.symm (hred v))

/-- The variety $\mathbf{SL}$ of semilattices (commutative bands), defined by $x_0^2 = x_0$ and
$x_0 x_1 = x_1 x_0$. -/
def semilattice : Variety :=
  ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 0, FreeSemigroup.of 0),
    (FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 1 * FreeSemigroup.of 0)}
/-- Definitional unfolding of `Semigroup.Variety.semilattice`. -/
lemma semilattice_def :
    semilattice = ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 0, FreeSemigroup.of 0),
      (FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 1 * FreeSemigroup.of 0)} := rfl
/-- A semigroup belongs to `semilattice` if and only if it is a commutative band. -/
@[simp, grind =] theorem mem_semilattice_iff {S : Type*} [Semigroup S] :
    semilattice.Mem S ↔ IsBand S ∧ ∀ a b : S, a * b = b * a := by
  rw [semilattice_def, mem_ofIdentities_iff, Set.forall_mem_insert, Set.forall_mem_singleton,
    satisfiesIdentity_band_iff]
  exact and_congr_right fun _ ↦ sat_eq_iff_2 (· * ·) (fun a b ↦ b * a)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

private lemma lift_mul_of_mem_commBand {S : Type*} [Semigroup S] (hB : IsBand S)
    (hC : ∀ a b : S, a * b = b * a) (ρ : ℕ → S) {w : FreeSemigroup ℕ} {k : ℕ}
    (hk : k ∈ w.toList) : FreeSemigroup.lift ρ w * ρ k = FreeSemigroup.lift ρ w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => rw [FreeSemigroup.toList_of, List.mem_singleton] at hk; subst hk; exact hB (ρ k)
  | ih2 x y _ ihy =>
    rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.mem_append, List.mem_singleton]
      at hk
    rw [map_mul, FreeSemigroup.lift_of]
    rcases hk with rfl | hky
    · rw [mul_assoc, hC (FreeSemigroup.lift ρ y) (ρ k), ← mul_assoc, hB (ρ k)]
    · rw [mul_assoc, ihy hky]

private lemma lift_mul_lift_of_subset_commBand {S : Type*} [Semigroup S] (hB : IsBand S)
    (hC : ∀ a b : S, a * b = b * a) (ρ : ℕ → S) {u v : FreeSemigroup ℕ}
    (hsub : ∀ k ∈ u.toList, k ∈ v.toList) :
    FreeSemigroup.lift ρ v * FreeSemigroup.lift ρ u = FreeSemigroup.lift ρ v := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 x => rw [FreeSemigroup.lift_of]; exact lift_mul_of_mem_commBand hB hC ρ (hsub x (by simp))
  | ih2 x y _ ihy =>
    rw [map_mul, FreeSemigroup.lift_of, ← mul_assoc,
      lift_mul_of_mem_commBand hB hC ρ (hsub x (by simp))]
    exact ihy fun k hk ↦ hsub k (by simp [hk])

/-- Exact equational theory of $\mathbf{SL}$: $u$ and $v$ have the same set of variables. -/
@[simp, grind =] theorem semilattice_theory_iff {u v : FreeSemigroup ℕ} :
    semilattice.theory u v ↔ {n | n ∈ u.toList} = {n | n ∈ v.toList} := by
  refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
  · let c := eqFnCon (fun w ↦ {n | n ∈ w.toList}) fun {a₁ b₁ a₂ b₂} h₁ h₂ ↦ by
      ext n
      have hn₁ : n ∈ a₁.toList ↔ n ∈ b₁.toList := Set.ext_iff.mp h₁ n
      have hn₂ : n ∈ a₂.toList ↔ n ∈ b₂.toList := Set.ext_iff.mp h₂ n
      simp only [Set.mem_ofPred_eq, FreeSemigroup.toList_mul, List.mem_append, hn₁, hn₂]
    have hfi : c.IsFullyInvariant := fun σ a b hab ↦ by
      ext n; simp only [Set.mem_ofPred_eq, mem_toList_lift_iff]
      exact exists_congr fun k ↦ and_congr_left fun _ ↦ Set.ext_iff.mp hab k
    exact ((fullyInvariantConGen_le hfi).mpr fun p hp ↦ by
      rcases Set.mem_insert_iff.mp hp with rfl | hp'
      · ext n; simp
      · rw [Set.mem_singleton_iff] at hp'; subst hp'; ext n; simp [or_comm]) huv
  · obtain ⟨hB, hC⟩ := mem_semilattice_iff.mp semilattice.mem_quotient_theory
    refine (satisfiesIdentity_quotient_iff_of_isFullyInvariant semilattice.isFullyInvariant).mp
      fun ρ ↦ ?_
    have h1 := lift_mul_lift_of_subset_commBand hB hC ρ (u := v) (v := u)
      fun k hk ↦ (Set.ext_iff.mp h k).mpr hk
    have h2 := lift_mul_lift_of_subset_commBand hB hC ρ (u := u) (v := v)
      fun k hk ↦ (Set.ext_iff.mp h k).mp hk
    exact h1.symm.trans ((hC _ _).trans h2)

/-- The variety $\mathbf{LNB}$ of left-normal bands ($x_0^2 = x_0$, $x_0 x_1 x_2 = x_0 x_2 x_1$). -/
def leftNormalBand : Variety :=
  ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 0, FreeSemigroup.of 0),
    (FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2,
      FreeSemigroup.of 0 * FreeSemigroup.of 2 * FreeSemigroup.of 1)}
/-- Definitional unfolding of `Semigroup.Variety.leftNormalBand`. -/
lemma leftNormalBand_def :
    leftNormalBand = ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 0, FreeSemigroup.of 0),
      (FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2,
        FreeSemigroup.of 0 * FreeSemigroup.of 2 * FreeSemigroup.of 1)} := rfl
/-- A semigroup belongs to `leftNormalBand` iff it is a band satisfying $a b c = a c b$. -/
@[simp, grind =] theorem mem_leftNormalBand_iff {S : Type*} [Semigroup S] :
    leftNormalBand.Mem S ↔ IsBand S ∧ ∀ a b c : S, a * b * c = a * c * b := by
  rw [leftNormalBand_def, mem_ofIdentities_iff, Set.forall_mem_insert, Set.forall_mem_singleton,
    satisfiesIdentity_band_iff, satisfiesIdentity_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a b c ↦ ?_, fun h ρ ↦ by
    simp only [map_mul, FreeSemigroup.lift_of]; exact h ..⟩
  let ρ : ℕ → S | 0 => a | 1 => b | _ => c
  simpa only [ρ, map_mul, FreeSemigroup.lift_of] using h ρ

/-- The variety $\mathbf{LRB}$ of left-regular bands ($x_0^2 = x_0$, $x_0 x_1 x_0 = x_0 x_1$). -/
def leftRegularBand : Variety :=
  ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 0, FreeSemigroup.of 0),
    (FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 0,
      FreeSemigroup.of 0 * FreeSemigroup.of 1)}
/-- Definitional unfolding of `Semigroup.Variety.leftRegularBand`. -/
lemma leftRegularBand_def :
    leftRegularBand = ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 0, FreeSemigroup.of 0),
      (FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 0,
        FreeSemigroup.of 0 * FreeSemigroup.of 1)} := rfl
/-- A semigroup belongs to `leftRegularBand` iff it is a band satisfying $a b a = a b$. -/
@[simp, grind =] theorem mem_leftRegularBand_iff {S : Type*} [Semigroup S] :
    leftRegularBand.Mem S ↔ IsBand S ∧ ∀ a b : S, a * b * a = a * b := by
  rw [leftRegularBand_def, mem_ofIdentities_iff, Set.forall_mem_insert, Set.forall_mem_singleton,
    satisfiesIdentity_band_iff]
  exact and_congr_right fun _ ↦ sat_eq_iff_2 (fun a b ↦ a * b * a) (· * ·)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- The variety of commutative semigroups, defined by $x_0 x_1 = x_1 x_0$. -/
def comm : Variety :=
  ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 1, FreeSemigroup.of 1 * FreeSemigroup.of 0)}
/-- Definitional unfolding of `Semigroup.Variety.comm`. -/
lemma comm_def :
    comm = ofIdentities {(FreeSemigroup.of 0 * FreeSemigroup.of 1,
      FreeSemigroup.of 1 * FreeSemigroup.of 0)} := rfl
/-- A semigroup belongs to `comm` if and only if its multiplication is commutative. -/
@[simp, grind =] theorem mem_comm_iff {S : Type*} [Semigroup S] :
    comm.Mem S ↔ ∀ a b : S, a * b = b * a := by
  rw [comm_def, mem_ofIdentities_iff, Set.forall_mem_singleton]
  exact sat_eq_iff_2 (· * ·) (fun a b ↦ b * a) (fun _ ↦ by simp) (fun _ ↦ by simp)

end CanonicalVarieties

section KalickiScottAtoms

private lemma exists_witness_of_not_le {V W : Variety} (h : ¬ W ≤ V) :
    ∃ u v : FreeSemigroup ℕ, V.theory u v ∧ ¬ W.theory u v := by
  by_contra hnone; push Not at hnone; exact h fun u v huv ↦ hnone u v huv

private lemma exists_of_ne_of_not_zeroSemigroup_le {V : Variety} (h : ¬ zeroSemigroup ≤ V) :
    ∃ (a : ℕ) (w : FreeSemigroup ℕ), V.theory (FreeSemigroup.of a) w ∧ FreeSemigroup.of a ≠ w := by
  obtain ⟨u, v, hVuv, hnotZM⟩ := exists_witness_of_not_le h
  rw [zeroSemigroup_theory_iff] at hnotZM; push Not at hnotZM
  by_cases hu : u.length < 2
  · exact ⟨u.head, v, eq_of_of_length_lt_two hu ▸ hVuv, eq_of_of_length_lt_two hu ▸ hnotZM.1⟩
  · push Not at hu
    have hv := eq_of_of_length_lt_two (hnotZM.2 hu)
    exact ⟨v.head, u, hv ▸ V.theory.symm hVuv, hv ▸ hnotZM.1.symm⟩

/-- **Kalicki–Scott**: the variety $\mathbf{ZM}$ of null semigroups is an atom in `Variety`. -/
theorem isAtom_zeroSemigroup : IsAtom zeroSemigroup := by
  refine ⟨fun hbot ↦ ?_, fun V hV ↦ ?_⟩
  · rcases zeroSemigroup_theory_iff.mp (eq_bot_iff_theory_of_zero_one.mp hbot) with h | ⟨h, _⟩
    · exact absurd (congrArg FreeSemigroup.head h) (by decide)
    · simp at h
  · obtain ⟨a, w, hVaw, hne⟩ := exists_of_ne_of_not_zeroSemigroup_le hV.2
    rw [eq_bot_iff_theory_of_zero_one]
    by_cases hw : w.length < 2
    · have hweq := eq_of_of_length_lt_two hw
      have hab : a ≠ w.head := fun e ↦ hne (hweq ▸ congrArg FreeSemigroup.of e)
      let σ : ℕ → FreeSemigroup ℕ := fun n ↦
        if n = a then FreeSemigroup.of 0 else FreeSemigroup.of 1
      have hsub := V.isFullyInvariant σ _ _ hVaw
      rw [hweq, FreeSemigroup.lift_of, FreeSemigroup.lift_of] at hsub
      simpa only [σ, ite_true, hab.symm, ite_false] using hsub
    · push Not at hw
      have h0 := V.isFullyInvariant (fun _ ↦ FreeSemigroup.of 0) _ _ hVaw
      have h1 := V.isFullyInvariant (fun _ ↦ FreeSemigroup.of 1) _ _ hVaw
      rw [FreeSemigroup.lift_of] at h0 h1
      have hmid : V.theory (FreeSemigroup.lift (fun _ ↦ FreeSemigroup.of 0) w)
          (FreeSemigroup.lift (fun _ ↦ FreeSemigroup.of 1) w) :=
        hV.1 (zeroSemigroup_theory_iff.mpr (Or.inr
          ⟨hw.trans (freeSemigroup_length_lift_ge _ w),
           hw.trans (freeSemigroup_length_lift_ge _ w)⟩))
      exact V.theory.trans h0 (V.theory.trans hmid (V.theory.symm h1))

/-- **Kalicki–Scott**: the variety $\mathbf{LZ}$ of left-zero semigroups is an atom in `Variety`. -/
theorem isAtom_leftZero : IsAtom leftZero := by
  refine ⟨fun hbot ↦ absurd (leftZero_theory_iff.mp (eq_bot_iff_theory_of_zero_one.mp hbot))
      (by decide), fun V hV ↦ ?_⟩
  obtain ⟨u, v, hVuv, hnotLZ⟩ := exists_witness_of_not_le hV.2
  rw [leftZero_theory_iff] at hnotLZ
  have hfl : V.theory (FreeSemigroup.of u.firstLetter) (FreeSemigroup.of v.firstLetter) :=
    V.theory.trans
      (hV.1 ((leftZero_theory_iff (u := FreeSemigroup.of u.firstLetter) (v := u)).mpr rfl))
      (V.theory.trans hVuv
        (hV.1 ((leftZero_theory_iff (u := v) (v := FreeSemigroup.of v.firstLetter)).mpr rfl)))
  let σ : ℕ → FreeSemigroup ℕ := fun n ↦
    if n = u.firstLetter then FreeSemigroup.of 0 else FreeSemigroup.of 1
  rw [eq_bot_iff_theory_of_zero_one]
  simpa only [σ, FreeSemigroup.lift_of, ite_true, Ne.symm hnotLZ, ite_false] using
    V.isFullyInvariant σ _ _ hfl

/-- **Kalicki–Scott**: the variety $\mathbf{RZ}$ of right-zero semigroups is an atom in `Variety`.
-/
theorem isAtom_rightZero : IsAtom rightZero := by
  refine ⟨fun hbot ↦ absurd (rightZero_theory_iff.mp (eq_bot_iff_theory_of_zero_one.mp hbot))
      (by decide), fun V hV ↦ ?_⟩
  obtain ⟨u, v, hVuv, hnotRZ⟩ := exists_witness_of_not_le hV.2
  rw [rightZero_theory_iff] at hnotRZ
  have hll : V.theory (FreeSemigroup.of u.lastLetter) (FreeSemigroup.of v.lastLetter) :=
    V.theory.trans
      (hV.1 ((rightZero_theory_iff (u := FreeSemigroup.of u.lastLetter) (v := u)).mpr rfl))
      (V.theory.trans hVuv
        (hV.1 ((rightZero_theory_iff (u := v) (v := FreeSemigroup.of v.lastLetter)).mpr rfl)))
  let σ : ℕ → FreeSemigroup ℕ := fun n ↦
    if n = u.lastLetter then FreeSemigroup.of 0 else FreeSemigroup.of 1
  rw [eq_bot_iff_theory_of_zero_one]
  simpa only [σ, FreeSemigroup.lift_of, ite_true, Ne.symm hnotRZ, ite_false] using
    V.isFullyInvariant σ _ _ hll

/-- **Kalicki–Scott**: the variety $\mathbf{SL}$ of semilattices is an atom in `Variety`. -/
theorem isAtom_semilattice : IsAtom semilattice := by
  refine ⟨fun hbot ↦ ?_, fun V hV ↦ ?_⟩
  · have h0 : (0 : ℕ) ∈ (FreeSemigroup.of 1).toList :=
      (Set.ext_iff.mp (semilattice_theory_iff.mp (eq_bot_iff_theory_of_zero_one.mp hbot)) 0).mp
        (by simp)
    simp at h0
  · obtain ⟨u, v, hVuv, hnotSL⟩ := exists_witness_of_not_le hV.2
    rw [semilattice_theory_iff] at hnotSL
    have hstep : ∀ x y : FreeSemigroup ℕ, V.theory x y → (∃ a ∈ x.toList, a ∉ y.toList) →
        V.theory (FreeSemigroup.of 0) (FreeSemigroup.of 1) := by
      rintro x y hVxy ⟨a, hax, hay⟩
      let σ : ℕ → FreeSemigroup ℕ := fun n ↦
        if n = a then FreeSemigroup.of 0 else FreeSemigroup.of 1
      have hmem : ∀ w n, n ∈ (FreeSemigroup.lift σ w).toList ↔
          (n = 0 ∧ a ∈ w.toList) ∨ (n = 1 ∧ ∃ k ∈ w.toList, k ≠ a) := fun w n ↦ by
        rw [mem_toList_lift_iff]
        refine ⟨fun ⟨k, hkw, hnk⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases hka : k = a
          · exact Or.inl ⟨by simpa [σ, hka] using hnk, hka ▸ hkw⟩
          · exact Or.inr ⟨by simpa [σ, hka] using hnk, k, hkw, hka⟩
        · rcases h with ⟨rfl, haw⟩ | ⟨rfl, k, hkw, hka⟩
          · exact ⟨a, haw, by simp [σ]⟩
          · exact ⟨k, hkw, by simp [σ, hka]⟩
      have hsub := V.isFullyInvariant σ x y hVxy
      have hy1 : semilattice.theory (FreeSemigroup.lift σ y) (FreeSemigroup.of 1) := by
        rw [semilattice_theory_iff]; ext n
        have hhy : ∃ k ∈ y.toList, k ≠ a :=
          ⟨y.head, List.mem_cons_self, fun h ↦ hay (h ▸ List.mem_cons_self)⟩
        simp [hmem, hay, hhy]
      by_cases hx1 : ∃ k ∈ x.toList, k ≠ a
      · have hx01 : semilattice.theory (FreeSemigroup.of 0 * FreeSemigroup.of 1)
            (FreeSemigroup.lift σ x) := by
          rw [semilattice_theory_iff]; ext n; simp [hmem, hax, hx1]
        have hV01 : V.theory (FreeSemigroup.of 0 * FreeSemigroup.of 1) (FreeSemigroup.of 1) :=
          V.theory.trans (hV.1 hx01) (V.theory.trans hsub (hV.1 hy1))
        let τ : ℕ → FreeSemigroup ℕ := fun n ↦
          if n = 0 then FreeSemigroup.of 1 else FreeSemigroup.of 0
        have hV10 : V.theory (FreeSemigroup.of 1 * FreeSemigroup.of 0) (FreeSemigroup.of 0) := by
          simpa only [τ, map_mul, FreeSemigroup.lift_of, ite_true, Nat.one_ne_zero, ite_false] using
            V.isFullyInvariant τ _ _ hV01
        have hcomm : V.theory (FreeSemigroup.of 0 * FreeSemigroup.of 1)
            (FreeSemigroup.of 1 * FreeSemigroup.of 0) :=
          hV.1 (semilattice_theory_iff.mpr (by ext n; simp [or_comm]))
        exact V.theory.trans (V.theory.symm hV10) (V.theory.trans (V.theory.symm hcomm) hV01)
      · have hx0 : semilattice.theory (FreeSemigroup.of 0) (FreeSemigroup.lift σ x) := by
          rw [semilattice_theory_iff]; ext n; simp [hmem, hax, hx1]
        exact V.theory.trans (hV.1 hx0) (V.theory.trans hsub (hV.1 hy1))
    rw [eq_bot_iff_theory_of_zero_one]
    by_cases hsub : ∃ a ∈ u.toList, a ∉ v.toList
    · exact hstep u v hVuv hsub
    · push Not at hsub
      have hsub' : ∃ a ∈ v.toList, a ∉ u.toList := by
        by_contra hnone; push Not at hnone; exact hnotSL (Set.ext fun n ↦ ⟨hsub n, hnone n⟩)
      exact hstep v u (V.theory.symm hVuv) hsub'

end KalickiScottAtoms

/-! ### 4. Volkov's Theorem: Neutrality of $\mathbf{ZM}$ in `Variety` -/

section VolkovNeutrality

private lemma freeSemigroup_length_ppow {X : Type*} (w : FreeSemigroup X) (m : ℕ+) :
    (ppow w m).length = (m : ℕ) * w.length := by
  induction m using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [ppow_succ, FreeSemigroup.length_mul, ih, PNat.add_coe, PNat.one_coe, Nat.add_mul,
      Nat.one_mul]

private lemma lift_const_of_eq_ppow (w : FreeSemigroup ℕ) :
    FreeSemigroup.lift (fun _ ↦ FreeSemigroup.of 0) w =
      ppow (FreeSemigroup.of 0) (⟨w.length, freeSemigroup_length_pos w⟩ : ℕ+) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 x y _ ihy =>
    rw [map_mul, FreeSemigroup.lift_of, ihy]
    let ly : ℕ+ := ⟨y.length, freeSemigroup_length_pos y⟩
    have hadd : (1 : ℕ+) + ly = (⟨(FreeSemigroup.of x * y).length,
        freeSemigroup_length_pos _⟩ : ℕ+) :=
      PNat.eq (by rw [PNat.add_coe, PNat.one_coe, PNat.mk_coe, PNat.mk_coe,
        FreeSemigroup.length_mul, FreeSemigroup.length_of])
    rw [← hadd, ppow_add, ppow_one]

/-- A variety $V$ fails to contain $\mathbf{ZM}$ iff $V$ satisfies $x_0 = x_0^m$ for some $m \ge 2$.
-/
theorem not_zeroSemigroup_le_iff (V : Variety) :
    ¬ zeroSemigroup ≤ V ↔
      ∃ m : ℕ+, 2 ≤ (m : ℕ) ∧ V.theory (FreeSemigroup.of 0) (ppow (FreeSemigroup.of 0) m) := by
  refine ⟨fun hnot ↦ ?_, fun ⟨m, hm, hV⟩ hle ↦ ?_⟩
  · obtain ⟨a, w, hVaw, hne⟩ := exists_of_ne_of_not_zeroSemigroup_le hnot
    by_cases hw : w.length < 2
    · have hweq := eq_of_of_length_lt_two hw
      have hab : a ≠ w.head := fun e ↦ hne (hweq ▸ congrArg FreeSemigroup.of e)
      let σ : ℕ → FreeSemigroup ℕ := fun n ↦
        if n = a then FreeSemigroup.of 0 else FreeSemigroup.of 0 * FreeSemigroup.of 0
      have hsub := V.isFullyInvariant σ _ _ hVaw
      rw [hweq, FreeSemigroup.lift_of, FreeSemigroup.lift_of] at hsub
      refine ⟨2, le_rfl, ?_⟩
      rw [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ, ppow_one]
      simpa only [σ, ite_true, hab.symm, ite_false] using hsub
    · push Not at hw
      have hsub := V.isFullyInvariant (fun _ ↦ FreeSemigroup.of 0) _ _ hVaw
      rw [FreeSemigroup.lift_of, lift_const_of_eq_ppow] at hsub
      exact ⟨⟨w.length, freeSemigroup_length_pos w⟩, hw, hsub⟩
  · rcases zeroSemigroup_theory_iff.mp (hle hV) with heq | ⟨h1, _⟩
    · have hlen := congrArg FreeSemigroup.length heq
      rw [FreeSemigroup.length_of, freeSemigroup_length_ppow, FreeSemigroup.length_of,
        Nat.mul_one] at hlen; omega
    · simp at h1

private lemma theory_ppow_step {V : Variety} {m : ℕ+} (hm : 2 ≤ (m : ℕ))
    (hV : V.theory (FreeSemigroup.of 0) (ppow (FreeSemigroup.of 0) m)) (w : FreeSemigroup ℕ) :
    ∀ k : ℕ, V.theory w (ppow w (⟨k * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+)) := by
  have hw : V.theory w (ppow w m) := by
    have hsub := V.isFullyInvariant (fun _ ↦ w) _ _ hV
    rwa [FreeSemigroup.lift_of, map_ppow, FreeSemigroup.lift_of] at hsub
  intro k
  induction k with
  | zero =>
    have h1 : (⟨0 * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = (1 : ℕ+) :=
      PNat.eq (by rw [PNat.mk_coe, PNat.one_coe]; simp)
    rw [h1, ppow_one]; exact V.theory.refl w
  | succ k ih =>
    have hmul : V.theory (ppow w (⟨k * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+))
        (ppow w (⟨(k + 1) * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+)) := by
      rcases k with _ | k'
      · have h0 : (⟨0 * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = (1 : ℕ+) :=
          PNat.eq (by rw [PNat.mk_coe, PNat.one_coe]; simp)
        have hm' : (⟨(0 + 1) * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = m :=
          PNat.eq (by rw [PNat.mk_coe]; omega)
        rw [h0, hm', ppow_one]; exact hw
      · let a : ℕ+ := ⟨(k' + 1) * ((m : ℕ) - 1), Nat.mul_pos (Nat.succ_pos _) (by omega)⟩
        have h1 : a + 1 = (⟨(k' + 1) * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) :=
          PNat.eq (by rw [PNat.add_coe, PNat.one_coe, PNat.mk_coe, PNat.mk_coe])
        have h2 : a + m = (⟨(k' + 1 + 1) * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) :=
          PNat.eq (by
            have hs : (k' + 1 + 1) * ((m : ℕ) - 1) = (k' + 1) * ((m : ℕ) - 1) + ((m : ℕ) - 1) :=
              Nat.succ_mul (k' + 1) _
            rw [PNat.add_coe, PNat.mk_coe, PNat.mk_coe, hs]; omega)
        rw [← h1, ← h2, ppow_add, ppow_add, ppow_one]; exact V.theory.mul (V.theory.refl _) hw
    exact V.theory.trans ih hmul

private lemma exists_common_ppow_of_not_zeroSemigroup_le {X Y : Variety}
    (hX : ¬ zeroSemigroup ≤ X) (hY : ¬ zeroSemigroup ≤ Y) :
    ∃ M : ℕ+, 2 ≤ (M : ℕ) ∧ (∀ w, X.theory w (ppow w M)) ∧ (∀ w, Y.theory w (ppow w M)) := by
  obtain ⟨m, hm, hXm⟩ := (not_zeroSemigroup_le_iff X).mp hX
  obtain ⟨n, hn, hYn⟩ := (not_zeroSemigroup_le_iff Y).mp hY
  let M : ℕ+ := ⟨((m : ℕ) - 1) * ((n : ℕ) - 1) + 1, Nat.succ_pos _⟩
  have hM2 : 2 ≤ (M : ℕ) := by
    have : 1 ≤ ((m : ℕ) - 1) * ((n : ℕ) - 1) := Nat.mul_pos (by omega) (by omega)
    change 2 ≤ ((m : ℕ) - 1) * ((n : ℕ) - 1) + 1; omega
  refine ⟨M, hM2, fun w ↦ ?_, fun w ↦ theory_ppow_step hn hYn w ((m : ℕ) - 1)⟩
  have hcomm : (⟨((n : ℕ) - 1) * ((m : ℕ) - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = M :=
    PNat.eq (by simp only [M, PNat.mk_coe, Nat.mul_comm])
  rw [← hcomm]; exact theory_ppow_step hm hXm w ((n : ℕ) - 1)

private lemma zeroSemigroup_inf_eq_bot_of_not_le {V : Variety} (h : ¬ zeroSemigroup ≤ V) :
    zeroSemigroup ⊓ V = ⊥ :=
  isAtom_zeroSemigroup.2 _ (lt_of_le_of_ne inf_le_left fun heq ↦ h (heq ▸ inf_le_right))

private lemma zeroSemigroup_inf_sup (X Y : Variety) :
    zeroSemigroup ⊓ (X ⊔ Y) = (zeroSemigroup ⊓ X) ⊔ (zeroSemigroup ⊓ Y) := by
  by_cases hX : zeroSemigroup ≤ X
  · rw [inf_eq_left.mpr (hX.trans le_sup_left), inf_eq_left.mpr hX, sup_eq_left.mpr inf_le_left]
  · by_cases hY : zeroSemigroup ≤ Y
    · rw [inf_eq_left.mpr (hY.trans le_sup_right), inf_eq_left.mpr hY, sup_eq_right.mpr inf_le_left]
    · obtain ⟨M, hM2, hXM, hYM⟩ := exists_common_ppow_of_not_zeroSemigroup_le hX hY
      have hXY : ¬ zeroSemigroup ≤ X ⊔ Y :=
        (not_zeroSemigroup_le_iff (X ⊔ Y)).mpr ⟨M, hM2, hXM _, hYM _⟩
      rw [zeroSemigroup_inf_eq_bot_of_not_le hXY, zeroSemigroup_inf_eq_bot_of_not_le hX,
        zeroSemigroup_inf_eq_bot_of_not_le hY, bot_sup_eq]

private def volkovCaseARel (c y : Con (FreeSemigroup ℕ)) (u v : FreeSemigroup ℕ) : Prop :=
  if 2 ≤ u.length then
    if 2 ≤ v.length then c u v else ∃ w, 2 ≤ w.length ∧ c u w ∧ y w v
  else
    if 2 ≤ v.length then ∃ w, 2 ≤ w.length ∧ y u w ∧ c w v
    else y u v ∨ ∃ w₁ w₂, 2 ≤ w₁.length ∧ 2 ≤ w₂.length ∧ y u w₁ ∧ c w₁ w₂ ∧ y w₂ v

private lemma volkovCaseARel_map {c y : Con (FreeSemigroup ℕ)}
    (hcy : ∀ a b, 2 ≤ a.length → 2 ≤ b.length → y a b → c a b)
    (f : FreeSemigroup ℕ → FreeSemigroup ℕ) (hlen : ∀ w, 2 ≤ (f w).length)
    (hfc : ∀ {a b}, c a b → c (f a) (f b)) (hfy : ∀ {a b}, y a b → y (f a) (f b))
    {u v : FreeSemigroup ℕ} (huv : volkovCaseARel c y u v) : c (f u) (f v) := by
  by_cases hu : 2 ≤ u.length <;> by_cases hv : 2 ≤ v.length <;>
    simp only [volkovCaseARel, hu, hv, ite_true, ite_false] at huv
  · exact hfc huv
  · rcases huv with ⟨w, _, huw, hwv⟩
    exact c.trans (hfc huw) (hcy _ _ (hlen w) (hlen v) (hfy hwv))
  · rcases huv with ⟨w, _, huw, hwv⟩
    exact c.trans (hcy _ _ (hlen u) (hlen w) (hfy huw)) (hfc hwv)
  · rcases huv with huy | ⟨w₁, w₂, _, _, huw₁, hw₁w₂, hw₂v⟩
    · exact hcy _ _ (hlen u) (hlen v) (hfy huy)
    · exact c.trans (hcy _ _ (hlen u) (hlen w₁) (hfy huw₁))
        (c.trans (hfc hw₁w₂) (hcy _ _ (hlen w₂) (hlen v) (hfy hw₂v)))

private def volkovCaseACon {c y : Con (FreeSemigroup ℕ)}
    (hcy : ∀ a b, 2 ≤ a.length → 2 ≤ b.length → y a b → c a b) : Con (FreeSemigroup ℕ) where
  r := volkovCaseARel c y
  iseqv :=
    ⟨fun a ↦ by
      by_cases ha : 2 ≤ a.length <;> simp only [volkovCaseARel, ha, ite_true, ite_false]
      · exact c.refl a
      · exact Or.inl (y.refl a),
     fun {a b} hab ↦ by
      by_cases ha : 2 ≤ a.length <;> by_cases hb : 2 ≤ b.length <;>
        simp only [volkovCaseARel, ha, hb, ite_true, ite_false] at hab ⊢
      · exact c.symm hab
      · rcases hab with ⟨w, hw, h1, h2⟩; exact ⟨w, hw, y.symm h2, c.symm h1⟩
      · rcases hab with ⟨w, hw, h1, h2⟩; exact ⟨w, hw, c.symm h2, y.symm h1⟩
      · exact hab.elim (fun h ↦ Or.inl (y.symm h)) fun ⟨w₁, w₂, h₁, h₂, h3, h4, h5⟩ ↦
          Or.inr ⟨w₂, w₁, h₂, h₁, y.symm h5, c.symm h4, y.symm h3⟩,
     fun {a b d} hab hbd ↦ by
      by_cases ha : 2 ≤ a.length <;> by_cases hb : 2 ≤ b.length <;> by_cases hd : 2 ≤ d.length <;>
        simp only [volkovCaseARel, ha, hb, hd, ite_true, ite_false] at hab hbd ⊢
      · exact c.trans hab hbd
      · rcases hbd with ⟨w, hw, h1, h2⟩; exact ⟨w, hw, c.trans hab h1, h2⟩
      · rcases hab with ⟨w₁, hw₁, h1, h2⟩; rcases hbd with ⟨w₂, hw₂, h3, h4⟩
        exact c.trans h1 (c.trans (hcy w₁ w₂ hw₁ hw₂ (y.trans h2 h3)) h4)
      · rcases hab with ⟨w, hw, h1, h2⟩
        rcases hbd with hby | ⟨w₁, w₂, hw₁, hw₂, h3, h4, h5⟩
        · exact ⟨w, hw, h1, y.trans h2 hby⟩
        · exact ⟨w₂, hw₂, c.trans h1 (c.trans (hcy w w₁ hw hw₁ (y.trans h2 h3)) h4), h5⟩
      · rcases hab with ⟨w, hw, h1, h2⟩; exact ⟨w, hw, h1, c.trans h2 hbd⟩
      · rcases hab with ⟨w₁, hw₁, h1, h2⟩; rcases hbd with ⟨w₂, hw₂, h3, h4⟩
        exact Or.inr ⟨w₁, w₂, hw₁, hw₂, h1, c.trans h2 h3, h4⟩
      · rcases hbd with ⟨w, hw, h3, h4⟩
        rcases hab with hay | ⟨w₁, w₂, hw₁, hw₂, h1, h2, h5⟩
        · exact ⟨w, hw, y.trans hay h3, h4⟩
        · exact ⟨w₁, hw₁, h1, c.trans h2 (c.trans (hcy w₂ w hw₂ hw (y.trans h5 h3)) h4)⟩
      · rcases hab with hay | ⟨w₁, w₂, hw₁, hw₂, h1, h2, h5⟩
        · rcases hbd with hby | ⟨w₃, w₄, hw₃, hw₄, h3, h4, h6⟩
          · exact Or.inl (y.trans hay hby)
          · exact Or.inr ⟨w₃, w₄, hw₃, hw₄, y.trans hay h3, h4, h6⟩
        · rcases hbd with hby | ⟨w₃, w₄, hw₃, hw₄, h3, h4, h6⟩
          · exact Or.inr ⟨w₁, w₂, hw₁, hw₂, h1, h2, y.trans h5 hby⟩
          · exact Or.inr ⟨w₁, w₄, hw₁, hw₄, h1,
              c.trans h2 (c.trans (hcy w₂ w₃ hw₂ hw₃ (y.trans h5 h3)) h4), h6⟩⟩
  mul' {a₁ b₁ a₂ b₂} h₁ h₂ := by
    simp only [volkovCaseARel, freeSemigroup_length_mul_ge_two, ite_true]
    exact c.trans
      (volkovCaseARel_map hcy (· * a₂) (fun _ ↦ freeSemigroup_length_mul_ge_two _ _)
        (fun h ↦ c.mul h (c.refl _)) (fun h ↦ y.mul h (y.refl _)) h₁)
      (volkovCaseARel_map hcy (b₁ * ·) (fun _ ↦ freeSemigroup_length_mul_ge_two _ _)
        (fun h ↦ c.mul (c.refl _) h) (fun h ↦ y.mul (y.refl _) h) h₂)

private lemma zeroSemigroup_sup_inf_of_le {X Y : Variety} (hX : zeroSemigroup ≤ X) :
    (zeroSemigroup ⊔ X) ⊓ (zeroSemigroup ⊔ Y) ≤ zeroSemigroup ⊔ (X ⊓ Y) := by
  let c : Con (FreeSemigroup ℕ) := ((zeroSemigroup ⊔ X) ⊓ (zeroSemigroup ⊔ Y)).theory
  have hcy : ∀ a b, 2 ≤ a.length → 2 ≤ b.length → Y.theory a b → c a b := fun a b ha hb hab ↦
    (le_sup_right : (zeroSemigroup ⊔ Y).theory ≤ c)
      ⟨zeroSemigroup_theory_iff.mpr (Or.inr ⟨ha, hb⟩), hab⟩
  let d : Con (FreeSemigroup ℕ) := volkovCaseACon hcy
  have hXd : X.theory ≤ d := fun u v huv ↦ by
    rcases zeroSemigroup_theory_iff.mp (hX huv) with rfl | ⟨hu, hv⟩
    · exact d.refl u
    · change volkovCaseARel c Y.theory u v
      simp only [volkovCaseARel, hu, hv, ite_true]
      exact (le_sup_left : (zeroSemigroup ⊔ X).theory ≤ c)
        ⟨zeroSemigroup_theory_iff.mpr (Or.inr ⟨hu, hv⟩), huv⟩
  have hYd : Y.theory ≤ d := fun u v huv ↦ by
    change volkovCaseARel c Y.theory u v
    by_cases hu : 2 ≤ u.length <;> by_cases hv : 2 ≤ v.length <;>
      simp only [volkovCaseARel, hu, hv, ite_true, ite_false]
    · exact hcy u v hu hv huv
    · exact ⟨u, hu, c.refl u, huv⟩
    · exact ⟨v, hv, huv, c.refl v⟩
    · exact Or.inl huv
  intro u v ⟨hZM, hXY⟩
  rcases zeroSemigroup_theory_iff.mp hZM with rfl | ⟨hu, hv⟩
  · exact c.refl u
  · have hduv : volkovCaseARel c Y.theory u v := (sup_le hXd hYd : (X ⊓ Y).theory ≤ d) hXY
    simpa only [volkovCaseARel, hu, hv, ite_true] using hduv

private lemma zeroSemigroup_sup_inf (X Y : Variety) :
    zeroSemigroup ⊔ (X ⊓ Y) = (zeroSemigroup ⊔ X) ⊓ (zeroSemigroup ⊔ Y) := by
  refine le_antisymm sup_inf_le ?_
  by_cases hX : zeroSemigroup ≤ X
  · exact zeroSemigroup_sup_inf_of_le hX
  · by_cases hY : zeroSemigroup ≤ Y
    · rw [inf_comm X Y, inf_comm (zeroSemigroup ⊔ X) (zeroSemigroup ⊔ Y)]
      exact zeroSemigroup_sup_inf_of_le hY
    · obtain ⟨M, hM2, hXM, hYM⟩ := exists_common_ppow_of_not_zeroSemigroup_le hX hY
      let powM : FreeSemigroup ℕ → FreeSemigroup ℕ := fun w ↦ if w.length = 1 then ppow w M else w
      have hpow_len : ∀ w, 2 ≤ (powM w).length := fun w ↦ by
        dsimp only [powM]; split_ifs with h1
        · rw [freeSemigroup_length_ppow, h1, Nat.mul_one]; exact hM2
        · have := freeSemigroup_length_pos w; omega
      have hpow_ge : ∀ {w}, 2 ≤ w.length → powM w = w := fun {w} hw ↦ by
        dsimp only [powM]; have hne : w.length ≠ 1 := by omega
        simp only [hne, ite_false]
      have hXpow : ∀ w, X.theory w (powM w) := fun w ↦ by
        dsimp only [powM]; split_ifs
        · exact hXM w
        · exact X.theory.refl w
      have hYpow : ∀ w, Y.theory w (powM w) := fun w ↦ by
        dsimp only [powM]; split_ifs
        · exact hYM w
        · exact Y.theory.refl w
      let c : Con (FreeSemigroup ℕ) := ((zeroSemigroup ⊔ X) ⊓ (zeroSemigroup ⊔ Y)).theory
      let d : Con (FreeSemigroup ℕ) :=
        { r := fun u v ↦ c (powM u) (powM v)
          iseqv := ⟨fun _ ↦ c.refl _, fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
          mul' := fun {a₁ b₁ a₂ b₂} h₁ h₂ ↦ by
            rw [hpow_ge (freeSemigroup_length_mul_ge_two a₁ a₂),
              hpow_ge (freeSemigroup_length_mul_ge_two b₁ b₂)]
            have hca : c (a₁ * a₂) (powM a₁ * powM a₂) :=
              (le_sup_left : (zeroSemigroup ⊔ X).theory ≤ c)
                ⟨zeroSemigroup_theory_iff.mpr (Or.inr ⟨freeSemigroup_length_mul_ge_two _ _,
                  freeSemigroup_length_mul_ge_two _ _⟩), X.theory.mul (hXpow a₁) (hXpow a₂)⟩
            have hcb : c (powM b₁ * powM b₂) (b₁ * b₂) :=
              (le_sup_left : (zeroSemigroup ⊔ X).theory ≤ c)
                ⟨zeroSemigroup_theory_iff.mpr (Or.inr ⟨freeSemigroup_length_mul_ge_two _ _,
                  freeSemigroup_length_mul_ge_two _ _⟩),
                 X.theory.mul (X.theory.symm (hXpow b₁)) (X.theory.symm (hXpow b₂))⟩
            exact c.trans hca (c.trans (c.mul h₁ h₂) hcb) }
      have hXd : X.theory ≤ d := fun u v huv ↦ (le_sup_left : (zeroSemigroup ⊔ X).theory ≤ c)
        ⟨zeroSemigroup_theory_iff.mpr (Or.inr ⟨hpow_len u, hpow_len v⟩),
         X.theory.trans (X.theory.symm (hXpow u)) (X.theory.trans huv (hXpow v))⟩
      have hYd : Y.theory ≤ d := fun u v huv ↦ (le_sup_right : (zeroSemigroup ⊔ Y).theory ≤ c)
        ⟨zeroSemigroup_theory_iff.mpr (Or.inr ⟨hpow_len u, hpow_len v⟩),
         Y.theory.trans (Y.theory.symm (hYpow u)) (Y.theory.trans huv (hYpow v))⟩
      intro u v ⟨hZM, hXY⟩
      rcases zeroSemigroup_theory_iff.mp hZM with rfl | ⟨hu, hv⟩
      · exact c.refl u
      · have hduv : c (powM u) (powM v) := (sup_le hXd hYd : (X ⊓ Y).theory ≤ d) hXY
        rwa [hpow_ge hu, hpow_ge hv] at hduv

private lemma zeroSemigroup_injective_pair :
    Function.Injective (fun V : Variety ↦ (zeroSemigroup ⊓ V, zeroSemigroup ⊔ V)) := by
  intro X Y hpair
  have hinf : zeroSemigroup ⊓ X = zeroSemigroup ⊓ Y := congrArg Prod.fst hpair
  have hsup : zeroSemigroup ⊔ X = zeroSemigroup ⊔ Y := congrArg Prod.snd hpair
  by_cases hX : zeroSemigroup ≤ X
  · have hY : zeroSemigroup ≤ Y := ((inf_eq_left.mpr hX).symm.trans hinf).le.trans inf_le_right
    rw [← sup_eq_right.mpr hX, hsup, sup_eq_right.mpr hY]
  · have hY : ¬ zeroSemigroup ≤ Y := fun hY ↦
      isAtom_zeroSemigroup.1 ((zeroSemigroup_inf_eq_bot_of_not_le hX).symm.trans
        (hinf.trans (inf_eq_left.mpr hY))).symm
    obtain ⟨M, hM2, hXM, hYM⟩ := exists_common_ppow_of_not_zeroSemigroup_le hX hY
    refine Variety.ext (Con.ext fun u v ↦ ?_)
    have hlen : ∀ w : FreeSemigroup ℕ, 2 ≤ (ppow w M).length := fun w ↦ by
      rw [freeSemigroup_length_ppow]
      exact hM2.trans (Nat.le_mul_of_pos_right _ (freeSemigroup_length_pos w))
    have hzm : zeroSemigroup.theory (ppow u M) (ppow v M) :=
      zeroSemigroup_theory_iff.mpr (Or.inr ⟨hlen u, hlen v⟩)
    have hsup_iff : (zeroSemigroup ⊔ X).theory (ppow u M) (ppow v M) ↔
        (zeroSemigroup ⊔ Y).theory (ppow u M) (ppow v M) := by rw [hsup]
    simp only [theory_sup_iff, hzm, true_and] at hsup_iff
    exact ⟨fun huv ↦ Y.theory.trans (hYM u) (Y.theory.trans (hsup_iff.mp
        (X.theory.trans (X.theory.symm (hXM u)) (X.theory.trans huv (hXM v))))
        (Y.theory.symm (hYM v))),
      fun huv ↦ X.theory.trans (hXM u) (X.theory.trans (hsup_iff.mpr
        (Y.theory.trans (Y.theory.symm (hYM u)) (Y.theory.trans huv (hYM v))))
        (X.theory.symm (hXM v)))⟩

/-- **Volkov's Neutrality Theorem**: the variety $\mathbf{ZM}$ of null semigroups is a neutral
element of the complete lattice `Semigroup.Variety` of all semigroup varieties. -/
theorem isNeutral_zeroSemigroup : Order.IsNeutral zeroSemigroup :=
  Order.isNeutral_iff_distrib_and_injective.mpr
    ⟨zeroSemigroup_inf_sup, zeroSemigroup_sup_inf, zeroSemigroup_injective_pair⟩

end VolkovNeutrality

/-! ### 5. Concrete `[Nontrivial]` Separation Witnesses -/

section NontrivialWitnesses

/-- Concrete `[Nontrivial]` separation witnesses for canonical semigroup varieties using
`FinMonogenic 2 1`, `LeftZeroSemigroup Bool`, `RightZeroSemigroup Bool`, and `InfSemigroup Bool`,
together with strict inclusions among atoms and band varieties. -/
theorem exists_nontrivial_variety_witnesses :
    (Nontrivial (FinMonogenic 2 1) ∧
        zeroSemigroup.Mem (FinMonogenic 2 1) ∧ comm.Mem (FinMonogenic 2 1) ∧
        ¬ leftZero.Mem (FinMonogenic 2 1) ∧ ¬ semilattice.Mem (FinMonogenic 2 1) ∧
        ¬ (⊥ : Variety).Mem (FinMonogenic 2 1)) ∧
      (Nontrivial (LeftZeroSemigroup Bool) ∧
        leftZero.Mem (LeftZeroSemigroup Bool) ∧ leftNormalBand.Mem (LeftZeroSemigroup Bool) ∧
        leftRegularBand.Mem (LeftZeroSemigroup Bool) ∧
        ¬ zeroSemigroup.Mem (LeftZeroSemigroup Bool) ∧
        ¬ rightZero.Mem (LeftZeroSemigroup Bool) ∧
        ¬ semilattice.Mem (LeftZeroSemigroup Bool) ∧ ¬ comm.Mem (LeftZeroSemigroup Bool)) ∧
      (Nontrivial (RightZeroSemigroup Bool) ∧
        rightZero.Mem (RightZeroSemigroup Bool) ∧
        ¬ leftZero.Mem (RightZeroSemigroup Bool) ∧ ¬ zeroSemigroup.Mem (RightZeroSemigroup Bool) ∧
        ¬ leftRegularBand.Mem (RightZeroSemigroup Bool)) ∧
      (Nontrivial (InfSemigroup Bool) ∧
        semilattice.Mem (InfSemigroup Bool) ∧ leftNormalBand.Mem (InfSemigroup Bool) ∧
        leftRegularBand.Mem (InfSemigroup Bool) ∧ comm.Mem (InfSemigroup Bool) ∧
        ¬ zeroSemigroup.Mem (InfSemigroup Bool) ∧
        ¬ leftZero.Mem (InfSemigroup Bool) ∧ ¬ rightZero.Mem (InfSemigroup Bool)) ∧
      (zeroSemigroup ≠ leftZero ∧ leftZero ≠ semilattice ∧ zeroSemigroup ≠ semilattice ∧
        leftZero < leftNormalBand ∧ semilattice < leftNormalBand) := by
  have : Nonempty (FinMonogenic 2 1) := ⟨FinMonogenic.gen⟩
  have hZM_mem : zeroSemigroup.Mem (FinMonogenic 2 1) :=
    mem_zeroSemigroup_iff.mpr isNullSemigroup_finMonogenic_two_one
  have hZM_not_LZ : ¬ leftZero.Mem (FinMonogenic 2 1) := fun h ↦ by
    have heq := congrArg (fun a : FinMonogenic 2 1 ↦ a.val.1)
      (mem_leftZero_iff.mp h FinMonogenic.gen FinMonogenic.gen)
    rw [FinMonogenic.val_mul, FinMonogenic.val_gen] at heq; exact absurd heq (by decide)
  have hZM_not_SL : ¬ semilattice.Mem (FinMonogenic 2 1) := fun h ↦ by
    have heq := congrArg (fun a : FinMonogenic 2 1 ↦ a.val.1)
      ((mem_semilattice_iff.mp h).1 FinMonogenic.gen)
    rw [FinMonogenic.val_mul, FinMonogenic.val_gen] at heq; exact absurd heq (by decide)
  have hLZ_mem : leftZero.Mem (LeftZeroSemigroup Bool) :=
    mem_leftZero_iff.mpr (LeftZeroSemigroup.isLeftZeroSemigroup Bool)
  have hLZ_LNB : leftNormalBand.Mem (LeftZeroSemigroup Bool) :=
    mem_leftNormalBand_iff.mpr ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hLZ_not_SL : ¬ semilattice.Mem (LeftZeroSemigroup Bool) := fun h ↦
    absurd (congrArg LeftZeroSemigroup.val ((mem_semilattice_iff.mp h).2 ⟨true⟩ ⟨false⟩))
      (by decide)
  have hSL_LNB : leftNormalBand.Mem (InfSemigroup Bool) :=
    mem_leftNormalBand_iff.mpr ⟨fun a ↦ a.isIdempotentElem, fun a b c ↦ by
      rw [mul_assoc, mul_comm b c, ← mul_assoc]⟩
  have hSL_not_LZ : ¬ leftZero.Mem (InfSemigroup Bool) := fun h ↦
    absurd (congrArg InfSemigroup.val (mem_leftZero_iff.mp h ⟨true⟩ ⟨false⟩)) (by decide)
  have hLZ_le_LNB : leftZero ≤ leftNormalBand := le_iff_mem.{0}.mpr fun S _ hS ↦ by
    rw [mem_leftZero_iff] at hS
    exact mem_leftNormalBand_iff.mpr ⟨fun a ↦ hS a a, fun a b c ↦ by rw [hS a b, hS a c, hS a b]⟩
  have hSL_le_LNB : semilattice ≤ leftNormalBand := le_iff_mem.{0}.mpr fun S _ hS ↦ by
    obtain ⟨hB, hC⟩ := mem_semilattice_iff.mp hS
    exact mem_leftNormalBand_iff.mpr ⟨hB, fun a b c ↦ by rw [mul_assoc, hC b c, ← mul_assoc]⟩
  refine ⟨⟨nontrivial_finMonogenic_two_one, hZM_mem,
      mem_comm_iff.mpr (isMonogenic_finMonogenic 2 1).mul_comm, hZM_not_LZ, hZM_not_SL,
      fun h ↦ (not_subsingleton_iff_nontrivial.mpr nontrivial_finMonogenic_two_one)
        (mem_bot_iff.mp h)⟩,
    ⟨inferInstance, hLZ_mem, hLZ_LNB, mem_leftRegularBand_iff.mpr ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
      fun h ↦ let ⟨_, hz⟩ := mem_zeroSemigroup_iff.mp h
        absurd (congrArg LeftZeroSemigroup.val ((hz ⟨true⟩ ⟨true⟩).trans (hz ⟨false⟩ ⟨false⟩).symm))
          (by decide),
      fun h ↦ absurd (congrArg LeftZeroSemigroup.val (mem_rightZero_iff.mp h ⟨true⟩ ⟨false⟩))
        (by decide),
      hLZ_not_SL,
      fun h ↦ absurd (congrArg LeftZeroSemigroup.val (mem_comm_iff.mp h ⟨true⟩ ⟨false⟩))
        (by decide)⟩,
    ⟨inferInstance, mem_rightZero_iff.mpr (RightZeroSemigroup.isRightZeroSemigroup Bool),
      fun h ↦ absurd (congrArg RightZeroSemigroup.val (mem_leftZero_iff.mp h ⟨true⟩ ⟨false⟩))
        (by decide),
      fun h ↦ let ⟨_, hz⟩ := mem_zeroSemigroup_iff.mp h
        absurd (congrArg RightZeroSemigroup.val ((hz ⟨true⟩ ⟨true⟩).trans
          (hz ⟨false⟩ ⟨false⟩).symm)) (by decide),
      fun h ↦ absurd (congrArg RightZeroSemigroup.val ((mem_leftRegularBand_iff.mp h).2
        ⟨true⟩ ⟨false⟩)) (by decide)⟩,
    ⟨inferInstance, mem_semilattice_iff.mpr ⟨fun a ↦ a.isIdempotentElem, mul_comm⟩, hSL_LNB,
      mem_leftRegularBand_iff.mpr ⟨fun a ↦ a.isIdempotentElem, fun a b ↦ by
        rw [mul_assoc, mul_comm b a, ← mul_assoc, a.isIdempotentElem.eq]⟩,
      mem_comm_iff.mpr mul_comm,
      fun h ↦ let ⟨_, hz⟩ := mem_zeroSemigroup_iff.mp h
        absurd (congrArg InfSemigroup.val ((hz ⟨true⟩ ⟨true⟩).trans (hz ⟨false⟩ ⟨false⟩).symm))
          (by decide),
      hSL_not_LZ,
      fun h ↦ absurd (congrArg InfSemigroup.val (mem_rightZero_iff.mp h ⟨false⟩ ⟨true⟩))
        (by decide)⟩,
    fun h ↦ hZM_not_LZ (h ▸ hZM_mem), fun h ↦ hLZ_not_SL (h ▸ hLZ_mem),
    fun h ↦ hZM_not_SL (h ▸ hZM_mem),
    lt_of_le_of_ne hLZ_le_LNB (fun h ↦ hSL_not_LZ (h ▸ hSL_LNB)),
    lt_of_le_of_ne hSL_le_LNB (fun h ↦ hLZ_not_SL (h ▸ hLZ_LNB))⟩

end NontrivialWitnesses

end Variety

end Semigroup
