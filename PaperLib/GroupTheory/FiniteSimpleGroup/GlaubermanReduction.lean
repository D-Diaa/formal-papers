module

public import PaperLib.GroupTheory.FiniteSimpleGroup.NagaoBlock
public import PaperLib.GroupTheory.FiniteSimpleGroup.ZStarElementary
public import PaperLib.GroupTheory.FiniteSimpleGroup.ZStarQuaternion
public import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter

/-!
# Glauberman's $Z^*$-Reduction to Generalized Quaternion Sylow $2$-Subgroups

This module proves the character-theoretic reduction step of Glauberman's $Z^*$-Theorem:
any minimal counterexample $(G, P, t)$ to the $Z^*$-property satisfies
1. $O_{2'}(G) = 1$,
2. $\langle t^G \rangle = G$,
3. $Z(G) = 1$,
4. $t$ is the unique involution of $P$, and consequently $P \cong Q_{2^{m+1}}$ for some $m \ge 2$.

The proof uses elementary $\pm 1$-eigenspace decomposition over `ZStarField`, Glauberman's product
lemma for involutions, central characters of class sums (`CentralCharacter`), and the principal
$2$-block corollaries (C1) and (C3) from `NagaoBlock`.

## Main declarations

- `PraegerSocle.ZStarProperty`
- `PraegerSocle.involution_trace_decomp`
- `PraegerSocle.character_eq_character_one_iff_of_involution`
- `PraegerSocle.irreducibleCharacter_involution_ne_one_of_normalClosure_eq_top`
- `PraegerSocle.minimal_piCore_eq_bot`
- `PraegerSocle.minimal_normalClosure_eq_top`
- `PraegerSocle.minimal_center_eq_bot`
- `PraegerSocle.minimal_unique_involution`
- `PraegerSocle.minimal_quaternion_sylow`
-/

public section

open scoped MonoidAlgebra

namespace PraegerSocle

/-- The $Z^*$-property for a finite group $G$: every isolated involution
$t \in P \in \mathrm{Syl}_2(G)$ is central modulo $O_{2'}(G)$. -/
def ZStarProperty (G : Type) [Group G] : Prop :=
  ∀ (P : Sylow 2 G) (t : G), IsIsolatedInvolution P t →
    ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G

@[simp]
theorem zStarProperty_iff (G : Type) [Group G] :
    ZStarProperty G ↔ ∀ (P : Sylow 2 G) (t : G), IsIsolatedInvolution P t →
      ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G := Iff.rfl

/-! ### 1. Elementary Involution Eigenvalue Decomposition -/

section InvolutionTrace

variable {k : Type*} [Field k] [CharZero k]
variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- For an involutive linear operator $f$ ($f^2 = \mathrm{id}$) on a finite-dimensional vector space
over a characteristic-zero field, $V$ decomposes into the $+1$ and $-1$ eigenspaces, so
$\mathrm{tr}(f) = a - b$ with $a + b = \dim V$. -/
theorem involution_trace_decomp {f : V →ₗ[k] V} (hf : f ∘ₗ f = LinearMap.id) :
    let Ppos : V →ₗ[k] V := (2 : k)⁻¹ • (LinearMap.id + f)
    let Pneg : V →ₗ[k] V := (2 : k)⁻¹ • (LinearMap.id - f)
    Module.finrank k (LinearMap.range Ppos) + Module.finrank k (LinearMap.range Pneg) =
        Module.finrank k V ∧
      LinearMap.trace k V f =
        (Module.finrank k (LinearMap.range Ppos) : k) -
          (Module.finrank k (LinearMap.range Pneg) : k) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  let Ppos : V →ₗ[k] V := (2 : k)⁻¹ • (LinearMap.id + f)
  let Pneg : V →ₗ[k] V := (2 : k)⁻¹ • (LinearMap.id - f)
  have hsum : Ppos + Pneg = LinearMap.id := by
    ext v
    simp only [Ppos, Pneg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [← smul_add, add_add_sub_cancel, ← two_smul k v, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hsub : Ppos - Pneg = f := by
    ext v
    simp only [Ppos, Pneg, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply]
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul k (f v), smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hf_apply : ∀ v : V, f (f v) = v := fun v ↦ by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hf v
  have hpos_id : Ppos ∘ₗ Ppos = Ppos := by
    ext v
    simp only [Ppos, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, hf_apply]
    rw [← smul_add, add_comm (f v) v, ← two_smul k (v + f v), smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ h2, mul_one]
  have hneg_id : Pneg ∘ₗ Pneg = Pneg := by
    ext v
    simp only [Pneg, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hf_apply]
    rw [← smul_sub]
    have hcalc : (v - f v) - (f v - v) = (2 : k) • (v - f v) := by
      rw [two_smul]; abel
    rw [hcalc, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  have hpos_neg : Ppos ∘ₗ Pneg = 0 := by
    ext v
    simp only [Ppos, Pneg, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, map_smul, map_sub, hf_apply]
    rw [← smul_sub]
    have h0 : (v + f v) - (f v + v) = 0 := by abel
    rw [h0, smul_zero, smul_zero]
  have hneg_pos : Pneg ∘ₗ Ppos = 0 := by
    ext v
    simp only [Ppos, Pneg, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, map_smul, map_add, hf_apply]
    rw [← smul_add]
    have h0 : (v - f v) + (f v - v) = 0 := by abel
    rw [h0, smul_zero, smul_zero]
  have hmem_pos : ∀ v : V, v ∈ LinearMap.range Ppos ↔ Ppos v = v := fun v ↦
    ⟨fun ⟨w, hw⟩ ↦ by rw [← hw]; exact LinearMap.congr_fun hpos_id w, fun h ↦ ⟨v, h⟩⟩
  have hmem_neg : ∀ v : V, v ∈ LinearMap.range Pneg ↔ Pneg v = v := fun v ↦
    ⟨fun ⟨w, hw⟩ ↦ by rw [← hw]; exact LinearMap.congr_fun hneg_id w, fun h ↦ ⟨v, h⟩⟩
  let eqv : (LinearMap.range Ppos × LinearMap.range Pneg) ≃ₗ[k] V :=
    { toFun := fun pq ↦ pq.1.1 + pq.2.1
      map_add' := fun a b ↦ by
        change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel
      map_smul' := fun _ _ ↦ by simp [smul_add]
      invFun := fun v ↦ (⟨Ppos v, ⟨v, rfl⟩⟩, ⟨Pneg v, ⟨v, rfl⟩⟩)
      left_inv := fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change Ppos (p + q) = p
          rw [map_add, (hmem_pos p).mp hp, ← (hmem_neg q).mp hq]
          have h0 : Ppos (Pneg q) = 0 := by
            simpa [LinearMap.comp_apply] using LinearMap.congr_fun hpos_neg q
          rw [h0, add_zero]
        · change Pneg (p + q) = q
          rw [map_add, ← (hmem_pos p).mp hp, (hmem_neg q).mp hq]
          have h0 : Pneg (Ppos p) = 0 := by
            simpa [LinearMap.comp_apply] using LinearMap.congr_fun hneg_pos p
          rw [h0, zero_add]
      right_inv := fun v ↦ by
        change Ppos v + Pneg v = v
        simpa [LinearMap.add_apply] using LinearMap.congr_fun hsum v }
  constructor
  · rw [← Module.finrank_prod, eqv.finrank_eq]
  · have hconj : eqv.conj
        ((LinearMap.id : LinearMap.range Ppos →ₗ[k] LinearMap.range Ppos).prodMap
          (-LinearMap.id : LinearMap.range Pneg →ₗ[k] LinearMap.range Pneg)) = f := by
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.neg_apply]
      change Ppos v + -(Pneg v) = f v
      rw [← sub_eq_add_neg]
      simpa [LinearMap.sub_apply] using LinearMap.congr_fun hsub v
    calc LinearMap.trace k V f
        = LinearMap.trace k V (eqv.conj
            ((LinearMap.id : LinearMap.range Ppos →ₗ[k] LinearMap.range Ppos).prodMap
              (-LinearMap.id : LinearMap.range Pneg →ₗ[k] LinearMap.range Pneg))) := by
            rw [hconj]
      _ = (Module.finrank k (LinearMap.range Ppos) : k) -
            (Module.finrank k (LinearMap.range Pneg) : k) := by
            rw [LinearMap.trace_conj', LinearMap.trace_prodMap', map_neg, LinearMap.trace_id,
              LinearMap.trace_id, sub_eq_add_neg]

/-- An involutive operator $f$ has $\mathrm{tr}(f) = \dim V$ iff $f = \mathrm{id}$. -/
theorem involution_trace_eq_finrank_iff {f : V →ₗ[k] V} (hf : f ∘ₗ f = LinearMap.id) :
    LinearMap.trace k V f = (Module.finrank k V : k) ↔ f = LinearMap.id := by
  constructor
  · intro htr
    let Ppos : V →ₗ[k] V := (2 : k)⁻¹ • (LinearMap.id + f)
    let Pneg : V →ₗ[k] V := (2 : k)⁻¹ • (LinearMap.id - f)
    obtain ⟨hdim, htr_eq⟩ := involution_trace_decomp hf
    change Module.finrank k (LinearMap.range Ppos) + Module.finrank k (LinearMap.range Pneg) =
      Module.finrank k V at hdim
    change LinearMap.trace k V f =
      (Module.finrank k (LinearMap.range Ppos) : k) -
        (Module.finrank k (LinearMap.range Pneg) : k) at htr_eq
    set a := Module.finrank k (LinearMap.range Ppos)
    set b := Module.finrank k (LinearMap.range Pneg)
    have h2b : ((2 * b : ℕ) : k) = 0 := by
      have hdim_k : (a : k) + (b : k) = (Module.finrank k V : k) := by exact_mod_cast hdim
      have hdiff : (a : k) + (b : k) - ((a : k) - (b : k)) = 0 := by
        rw [hdim_k, ← htr_eq, htr, sub_self]
      push_cast
      calc (2 : k) * (b : k) = (a : k) + (b : k) - ((a : k) - (b : k)) := by ring
        _ = 0 := hdiff
    have hb0 : b = 0 := by
      have := Nat.cast_eq_zero.mp h2b
      omega
    have hsub : Subsingleton (LinearMap.range Pneg) := Module.finrank_zero_iff.mp hb0
    refine LinearMap.ext fun v ↦ ?_
    have h0 : Pneg v = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨Pneg v, ⟨v, rfl⟩⟩ : LinearMap.range Pneg) 0)
    simp only [Pneg, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      smul_eq_zero] at h0
    have hne : (2 : k)⁻¹ ≠ 0 := inv_ne_zero two_ne_zero
    exact (sub_eq_zero.mp (h0.resolve_left hne)).symm
  · rintro rfl
    exact LinearMap.trace_id k V

/-- An involutive operator $f$ has $\mathrm{tr}(f) = -\dim V$ iff $f = -\mathrm{id}$. -/
theorem involution_trace_eq_neg_finrank_iff {f : V →ₗ[k] V} (hf : f ∘ₗ f = LinearMap.id) :
    LinearMap.trace k V f = -(Module.finrank k V : k) ↔ f = -LinearMap.id := by
  have hnf : (-f) ∘ₗ (-f) = LinearMap.id := by
    rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, hf]
  have h := involution_trace_eq_finrank_iff hnf
  rw [map_neg, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg] at h
  exact h

/-- For a finite-dimensional representation $\rho$ over a characteristic-zero field and an
involution $t$ ($t^2 = 1$), $\chi_\rho(t) = \chi_\rho(1)$ iff $\rho(t) = 1$. -/
theorem character_eq_character_one_iff_of_involution {G : Type*} [Group G]
    (ρ : Representation k G V) {t : G} (ht : t * t = 1) :
    ρ.character t = ρ.character 1 ↔ ρ t = 1 := by
  have hf : ρ t ∘ₗ ρ t = LinearMap.id := by
    change ρ t * ρ t = 1
    rw [← map_mul, ht, map_one]
  rw [ρ.char_one, Representation.character]
  exact involution_trace_eq_finrank_iff hf

/-- For a finite-dimensional representation $\rho$ over a characteristic-zero field and an
involution $t$ ($t^2 = 1$), $\chi_\rho(t) = -\chi_\rho(1)$ iff $\rho(t) = -1$. -/
theorem character_eq_neg_character_one_iff_of_involution {G : Type*} [Group G]
    (ρ : Representation k G V) {t : G} (ht : t * t = 1) :
    ρ.character t = -ρ.character 1 ↔ ρ t = -1 := by
  have hf : ρ t ∘ₗ ρ t = LinearMap.id := by
    change ρ t * ρ t = 1
    rw [← map_mul, ht, map_one]
  rw [ρ.char_one, Representation.character]
  exact involution_trace_eq_neg_finrank_iff hf

end InvolutionTrace

/-- If $\langle t^G \rangle = G$ and $t^2 = 1$, then every non-trivial irreducible character of $G$
over `ZStarField` satisfies $\chi(t) \ne \chi(1)$. -/
theorem irreducibleCharacter_involution_ne_one_of_normalClosure_eq_top {G : Type} [Group G]
    [Finite G] [Invertible (Nat.card G : ZStarField)] {t : G} (ht : t * t = 1)
    (hnc : Subgroup.normalClosure ({t} : Set G) = ⊤)
    {i : Fin (Nat.card (ConjClasses G))}
    (hne : TauCeti.irreducibleCharacter ZStarField i ≠ fun _ : G ↦ (1 : ZStarField)) :
    TauCeti.irreducibleCharacter ZStarField i t ≠ TauCeti.irreducibleCharacter ZStarField i 1 := by
  intro heq
  let _ : Fintype G := Fintype.ofFinite G
  let ρ := TauCeti.irreducibleRepresentation ZStarField i
  have hρt : ρ t = 1 := by
    rw [← TauCeti.character_irreducibleRepresentation] at heq
    exact (character_eq_character_one_iff_of_involution ρ ht).mp heq
  have hker : ρ.ker = ⊤ := by
    rw [eq_top_iff, ← hnc]
    refine Subgroup.normalClosure_le_normal fun x hx ↦ ?_
    rw [Set.mem_singleton_iff.mp hx]
    exact hρt
  have hconst : ∀ g : G, TauCeti.irreducibleCharacter ZStarField i g =
      (TauCeti.characterDegree ZStarField i : ZStarField) := fun g ↦ by
    have hρg : ρ g = 1 := (MonoidHom.mem_ker (f := ρ)).mp (hker ▸ trivial)
    rw [← TauCeti.irreducibleCharacter_one, ← TauCeti.character_irreducibleRepresentation,
      Representation.character, Representation.character, hρg, map_one ρ]
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one (G := G) ZStarField
  have hi_ne : i ≠ i₀ := fun h ↦ hne (h ▸ hi₀)
  have horth := TauCeti.card_inv_mul_sum_characterTable_mul_characterTable_inv
    (k := ZStarField) (G := G) i i₀
  rw [ite_eq_right hi_ne] at horth
  simp only [TauCeti.characterTable_apply, hi₀, mul_one, hconst, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card] at horth
  have hGne : (Nat.card G : ZStarField) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hGne, one_mul] at horth
  exact Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ZStarField i).ne' horth

/-! ### 2. Group-Theoretic Helpers for Minimal Counterexamples -/

/-- Conjugation transports an isolated involution to the conjugate Sylow $2$-subgroup. -/
theorem IsIsolatedInvolution.conj {G : Type*} [Group G] {P : Sylow 2 G} {t : G}
    (ht : IsIsolatedInvolution P t) (g : G) :
    IsIsolatedInvolution (g • P) (g * t * g⁻¹) := by
  refine ⟨⟨t, ht.1, rfl⟩, fun h1 ↦ ht.2.1 (by
      have := congrArg (fun x ↦ g⁻¹ * x * g) h1
      simpa [mul_assoc] using this),
    by calc (g * t * g⁻¹) * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
      _ = 1 := by rw [ht.2.2.1]; group,
    fun h hh ↦ ?_⟩
  rcases hh with ⟨p, hpP, hp⟩
  have hconj : (g⁻¹ * h * g) * t * (g⁻¹ * h * g)⁻¹ = p := by
    calc (g⁻¹ * h * g) * t * (g⁻¹ * h * g)⁻¹ = g⁻¹ * (h * (g * t * g⁻¹) * h⁻¹) * g := by group
      _ = g⁻¹ * (g * p * g⁻¹) * g := by rw [← hp]; rfl
      _ = p := by group
  have hpeq : p = t := hconj ▸ ht.2.2.2 (g⁻¹ * h * g) (hconj.symm ▸ hpP)
  rw [← hp, hpeq]; rfl

/-- The $O_\pi$-core of a normal subgroup $N \trianglelefteq G$ maps to a normal subgroup of $G$. -/
private lemma piCore_map_subtype_normal {G : Type*} [Group G]
    (π : Set ℕ) (N : Subgroup G) [hN : N.Normal] :
    ((Subgroup.piCore π N).map N.subtype).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  rcases hx with ⟨n, hn, rfl⟩
  let φ : N ≃* N :=
    { toFun := fun y ↦ ⟨g * y.1 * g⁻¹, hN.conj_mem y.1 y.2 g⟩
      invFun := fun y ↦ ⟨g⁻¹ * y.1 * g, by simpa using hN.conj_mem y.1 y.2 g⁻¹⟩
      left_inv := fun y ↦ Subtype.ext (by group)
      right_inv := fun y ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext <| by
        change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹)
        group }
  have hmem : φ n ∈ Subgroup.piCore π N := by
    rw [← MulEquiv.map_piCore φ π]
    exact ⟨n, hn, rfl⟩
  exact ⟨φ n, hmem, rfl⟩

/-- Elements of $P \sqcup K$ (with $K \trianglelefteq G$) factor as $p \cdot k$ with $p \in P$
and $k \in K$. -/
private lemma exists_mul_of_mem_sup_normal_right {G : Type*} [Group G]
    (P K : Subgroup G) [hK : K.Normal] {x : G} (hx : x ∈ P ⊔ K) :
    ∃ p ∈ P, ∃ k ∈ K, x = p * k := by
  rw [Subgroup.sup_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hp | hk
    · exact ⟨y, hp, 1, K.one_mem, (mul_one y).symm⟩
    · exact ⟨1, P.one_mem, y, hk, (one_mul y).symm⟩
  | one => exact ⟨1, P.one_mem, 1, K.one_mem, (one_mul 1).symm⟩
  | mul a b _ _ iha ihb =>
    rcases iha with ⟨p₁, hp₁, k₁, hk₁, rfl⟩
    rcases ihb with ⟨p₂, hp₂, k₂, hk₂, rfl⟩
    refine ⟨p₁ * p₂, P.mul_mem hp₁ hp₂, (p₂⁻¹ * k₁ * p₂) * k₂,
      K.mul_mem (by simpa using hK.conj_mem k₁ hk₁ p₂⁻¹) hk₂, by group⟩
  | inv a _ iha =>
    rcases iha with ⟨p, hp, k, hk, rfl⟩
    refine ⟨p⁻¹, P.inv_mem hp, p * k⁻¹ * p⁻¹, hK.conj_mem k⁻¹ (K.inv_mem hk) p, by group⟩

/-! ### 3. Structural Properties of a Minimal Counterexample -/

section MinimalCounterexample

variable {G : Type} [Group G] [Finite G]
variable {P : Sylow 2 G} {t : G}

/-- In a minimal counterexample to the $Z^*$-property, $O_{2'}(G) = 1$. -/
theorem minimal_piCore_eq_bot (ht : IsIsolatedInvolution P t)
    (hfail : ¬ ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G)
    (hIH : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → ZStarProperty H) :
    Subgroup.piCore ({2}ᶜ : Set ℕ) G = ⊥ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hne
  let K := Subgroup.piCore ({2}ᶜ : Set ℕ) G
  have hK_gt1 : 1 < Nat.card K := by
    have hpos : 0 < Nat.card K := Nat.card_pos
    have hne1 : Nat.card K ≠ 1 := fun h1 ↦ hne (Subgroup.card_eq_one.mp h1)
    omega
  have hquot_lt : Nat.card (G ⧸ K) < Nat.card G := by
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have hqpos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
    nlinarith
  let π := QuotientGroup.mk' K
  let Q : Sylow 2 (G ⧸ K) := P.mapSurjective (QuotientGroup.mk'_surjective K)
  have hQ : (Q : Subgroup (G ⧸ K)) = (P : Subgroup G).map π :=
    Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective K) P
  have htQ : IsIsolatedInvolution Q (π t) := by
    refine ⟨show π t ∈ (Q : Subgroup (G ⧸ K)) from hQ ▸ ⟨t, ht.1, rfl⟩,
      fun h1 ↦ ?_, by rw [← map_mul, ht.2.2.1, map_one], fun gbar hg ↦ ?_⟩
    · have htK : t ∈ K := (QuotientGroup.eq_one_iff t).mp h1
      have hord2 : orderOf (⟨t, htK⟩ : K) = 2 := by
        rw [← Subgroup.orderOf_coe]
        exact orderOf_eq_prime (by simpa [sq] using ht.2.2.1) ht.2.1
      exact (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) G).mem_of_prime_dvd_orderOf
        Nat.prime_two (g := (⟨t, htK⟩ : K)) (by rw [hord2]) rfl
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K gbar
      change _ ∈ (Q : Subgroup (G ⧸ K)) at hg
      rw [hQ] at hg
      have hconj_mem : g * t * g⁻¹ ∈ (P : Subgroup G) ⊔ K := by
        rcases hg with ⟨p, hp, hpeq⟩
        have hdiff : g * t * g⁻¹ * p⁻¹ ∈ K := by
          rw [← QuotientGroup.eq_one_iff]
          change π (g * t * g⁻¹ * p⁻¹) = 1
          rw [map_mul, map_inv]
          have : π (g * t * g⁻¹) = π p := by simpa [π, map_mul, map_inv] using hpeq.symm
          rw [this, mul_inv_cancel]
        have heq : g * t * g⁻¹ = (g * t * g⁻¹ * p⁻¹) * p := by group
        rw [heq]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hdiff) (Subgroup.mem_sup_left hp)
      let M : Subgroup G := (P : Subgroup G) ⊔ K
      have hPM : (P : Subgroup G) ≤ M := le_sup_left
      let PM_sub : Subgroup M := (P : Subgroup G).subgroupOf M
      have hPM2 : IsPGroup 2 PM_sub := by
        intro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := P.isPGroup ⟨x.1, hx⟩
        exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
      obtain ⟨S₁, hPM_S₁⟩ := hPM2.exists_le_sylow
      have hS₁_eq : (S₁ : Subgroup M) = PM_sub := by
        refine le_antisymm ?_ hPM_S₁
        have h2 : IsPGroup 2 ((S₁ : Subgroup M).map M.subtype) := S₁.isPGroup.map M.subtype
        have hPle : (P : Subgroup G) ≤ (S₁ : Subgroup M).map M.subtype := fun x hx ↦
          ⟨⟨x, hPM hx⟩, hPM_S₁ hx, rfl⟩
        have hS₁_eq_P : (S₁ : Subgroup M).map M.subtype = (P : Subgroup G) :=
          P.maximal_isPGroup.eq_of_ge h2 hPle
        intro y hy
        exact show y.1 ∈ (P : Subgroup G) from hS₁_eq_P ▸ ⟨y, hy, rfl⟩
      let u : M := ⟨g * t * g⁻¹, hconj_mem⟩
      have hu2 : IsPGroup 2 (Subgroup.zpowers u) := by
        have hu_sq : u * u = 1 := Subtype.ext <| by
          change (g * t * g⁻¹) * (g * t * g⁻¹) = 1
          calc (g * t * g⁻¹) * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
            _ = 1 := by rw [ht.2.2.1]; group
        have hord : orderOf u = 2 := orderOf_eq_prime (by simpa [sq] using hu_sq) fun h0 ↦
          ht.2.1 (by
            have h1 : g * t * g⁻¹ = 1 := congrArg Subtype.val h0
            have h2 := congrArg (fun x ↦ g⁻¹ * x * g) h1
            simpa [mul_assoc] using h2)
        exact IsPGroup.of_card (by rw [Nat.card_zpowers, hord]; exact (pow_one 2).symm)
      obtain ⟨S₂, hu_S₂⟩ := hu2.exists_le_sylow
      obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M S₂ S₁
      have hmu_P : m.1 * (g * t * g⁻¹) * m.1⁻¹ ∈ P := by
        have hmem : m * u * m⁻¹ ∈ (S₁ : Subgroup M) := by
          rw [← hm]; exact ⟨u, hu_S₂ (Subgroup.mem_zpowers u), rfl⟩
        rw [hS₁_eq] at hmem
        exact hmem
      obtain ⟨p, hpP, k, hkK, hm_eq⟩ := exists_mul_of_mem_sup_normal_right (P : Subgroup G) K m.2
      have hku_P : (k * g) * t * (k * g)⁻¹ ∈ P := by
        have h1 : (p⁻¹ * m.1) * (g * t * g⁻¹) * (p⁻¹ * m.1)⁻¹ ∈ P := by
          have heq : (p⁻¹ * m.1) * (g * t * g⁻¹) * (p⁻¹ * m.1)⁻¹ =
              p⁻¹ * (m.1 * (g * t * g⁻¹) * m.1⁻¹) * p := by group
          rw [heq]
          exact P.mul_mem (P.mul_mem (P.inv_mem hpP) hmu_P) hpP
        have hpm : p⁻¹ * m.1 = k := by rw [hm_eq]; group
        rw [hpm] at h1
        simpa [mul_assoc] using h1
      have hkg_eq : (k * g) * t * (k * g)⁻¹ = t := ht.2.2.2 (k * g) hku_P
      have hk1 : π k = 1 := (QuotientGroup.eq_one_iff k).mpr hkK
      have hπ_eq := congrArg π hkg_eq
      simpa [π, map_mul, map_inv, hk1, mul_assoc] using hπ_eq
  have hZ := hIH (G ⧸ K) hquot_lt Q (π t) htQ
  apply hfail
  intro h
  have hmem := hZ (π h)
  rw [Subgroup.piCore_quotient_piCore_eq_bot] at hmem
  have h1 : π (t * (h * t * h⁻¹)) = 1 := by
    simpa [π, map_mul, map_inv] using hmem
  exact (QuotientGroup.eq_one_iff _).mp h1

/-- In a minimal counterexample to the $Z^*$-property, $\langle t^G \rangle = G$. -/
theorem minimal_normalClosure_eq_top (ht : IsIsolatedInvolution P t)
    (hfail : ¬ ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G)
    (hIH : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → ZStarProperty H) :
    Subgroup.normalClosure ({t} : Set G) = ⊤ := by
  have hO : Subgroup.piCore ({2}ᶜ : Set ℕ) G = ⊥ := minimal_piCore_eq_bot ht hfail hIH
  let N := Subgroup.normalClosure ({t} : Set G)
  by_contra hne
  have hN_lt : Nat.card N < Nat.card G := by
    have hcard := Subgroup.card_mul_index N
    have hidx_gt1 : 1 < N.index := by
      have hne0 : N.index ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hcard; exact Nat.card_pos.ne' hcard.symm
      have hne1 : N.index ≠ 1 := fun h1 ↦ hne (Subgroup.index_eq_one.mp h1)
      omega
    have hNpos : 0 < Nat.card N := Nat.card_pos
    nlinarith
  have htN : t ∈ N := Subgroup.subset_normalClosure rfl
  let tN : N := ⟨t, htN⟩
  have htN2 : IsPGroup 2 (Subgroup.zpowers tN) := by
    have hord : orderOf tN = 2 := by
      rw [← Subgroup.orderOf_coe]
      exact orderOf_eq_prime (by simpa [sq] using ht.2.2.1) ht.2.1
    exact IsPGroup.of_card (by rw [Nat.card_zpowers, hord]; exact (pow_one 2).symm)
  obtain ⟨Q, htQ⟩ := htN2.exists_le_sylow
  have hQ_iso : IsIsolatedInvolution Q tN := ht.subgroup N htN Q (htQ (Subgroup.mem_zpowers tN))
  have hZ := hIH N hN_lt Q tN hQ_iso
  have hON : Subgroup.piCore ({2}ᶜ : Set ℕ) N = ⊥ := by
    have _ : ((Subgroup.piCore ({2}ᶜ : Set ℕ) N).map N.subtype).Normal :=
      piCore_map_subtype_normal ({2}ᶜ : Set ℕ) N
    have hpi : IsPiGroup ({2}ᶜ : Set ℕ) ((Subgroup.piCore ({2}ᶜ : Set ℕ) N).map N.subtype) :=
      (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) N).map N.subtype
    have hle :
        (Subgroup.piCore ({2}ᶜ : Set ℕ) N).map N.subtype ≤ Subgroup.piCore ({2}ᶜ : Set ℕ) G :=
      Subgroup.le_piCore_of_isPiGroup hpi
    rw [hO, le_bot_iff] at hle
    rw [eq_bot_iff]
    intro x hx
    have hx1 : x.1 ∈ (⊥ : Subgroup G) := hle ▸ ⟨x, hx, rfl⟩
    exact Subtype.ext hx1
  apply hfail
  intro g
  set u : G := g * t * g⁻¹
  have huN : u ∈ N := (Subgroup.normalClosure_normal (s := ({t} : Set G))).conj_mem t htN g
  have htu_mem := hZ ⟨u, huN⟩
  rw [hON] at htu_mem
  have hcomm_tu : t * (u * t * u⁻¹) = 1 := congrArg Subtype.val htu_mem
  have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_right <| by
    calc (g * t * g⁻¹) * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
      _ = 1 := by rw [ht.2.2.1]; group
  have hsq : (t * u) ^ 2 = 1 := by
    calc (t * u) ^ 2 = t * (u * t * u⁻¹) := by rw [sq, hu_inv]; group
      _ = 1 := hcomm_tu
  have hdvd2 : orderOf (t * u) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hodd : Odd (orderOf (t * u)) := ht.odd_orderOf_mul_conj g
  have hord1 : orderOf (t * u) = 1 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd2
    have hpos : 0 < orderOf (t * u) := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
    rw [Nat.odd_iff] at hodd
    omega
  rw [orderOf_eq_one_iff.mp hord1]
  exact (Subgroup.piCore ({2}ᶜ : Set ℕ) G).one_mem

/-- In a minimal counterexample to the $Z^*$-property, $Z(G) = 1$. -/
theorem minimal_center_eq_bot (ht : IsIsolatedInvolution P t)
    (hfail : ¬ ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G)
    (hIH : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → ZStarProperty H) :
    Subgroup.center G = ⊥ := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (Subgroup.center G) := Fintype.ofFinite _
  have hO : Subgroup.piCore ({2}ᶜ : Set ℕ) G = ⊥ := minimal_piCore_eq_bot ht hfail hIH
  by_contra hZne
  have h2Z : 2 ∣ Fintype.card (Subgroup.center G) := by
    rw [Fintype.card_eq_nat_card]
    by_contra hndvd
    have hpi : IsPiGroup ({2}ᶜ : Set ℕ) (Subgroup.center G) := by
      rw [isPiGroup_iff_prime_dvd_card]
      intro q _ hqdvd hq2
      rw [Set.mem_singleton_iff] at hq2
      exact hndvd (hq2 ▸ hqdvd)
    have hle : Subgroup.center G ≤ Subgroup.piCore ({2}ᶜ : Set ℕ) G :=
      Subgroup.le_piCore_of_isPiGroup hpi
    rw [hO, le_bot_iff] at hle
    exact hZne hle
  obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card 2 h2Z
  let z₀ : G := z.1
  have hz₀_ord : orderOf z₀ = 2 := by dsimp only [z₀]; rw [Subgroup.orderOf_coe z]; exact hz_ord
  have hz₀_ne1 : z₀ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hz₀_ord; omega
  have hz₀_sq : z₀ * z₀ = 1 := by rw [← sq, ← hz₀_ord, pow_orderOf_eq_one]
  have hz₀_ne_t : z₀ ≠ t := by
    intro heq
    apply hfail
    intro h
    have htc : t ∈ Subgroup.center G := heq ▸ z.2
    have hcomm : h * t = t * h := Subgroup.mem_center_iff.mp htc h
    have : t * (h * t * h⁻¹) = 1 := by
      calc t * (h * t * h⁻¹) = t * ((t * h) * h⁻¹) := by rw [hcomm]
        _ = t * t := by group
        _ = 1 := ht.2.2.1
    rw [this]
    exact (Subgroup.piCore ({2}ᶜ : Set ℕ) G).one_mem
  let Z₀ : Subgroup G := Subgroup.zpowers z₀
  have hZ₀_card : Nat.card Z₀ = 2 := by rw [Nat.card_zpowers, hz₀_ord]
  have hZ₀_center : Z₀ ≤ Subgroup.center G := by
    rw [Subgroup.zpowers_le]; exact z.2
  have hZ₀_norm : Z₀.Normal :=
    ⟨fun x hx g ↦ by
      have hc := Subgroup.mem_center_iff.mp (hZ₀_center hx) g
      have : g * x * g⁻¹ = x := by rw [hc]; group
      rwa [this]⟩
  have hZ₀_le_P : Z₀ ≤ P := by
    have hZ₀2 : IsPGroup 2 Z₀ := IsPGroup.of_card (by rw [hZ₀_card]; exact (pow_one 2).symm)
    obtain ⟨P', hZ₀P'⟩ := hZ₀2.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P' P
    intro x hx
    rw [← hg]
    have hconj : g⁻¹ * x * g ∈ Z₀ := by simpa using hZ₀_norm.conj_mem x hx g⁻¹
    exact ⟨g⁻¹ * x * g, hZ₀P' hconj, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
  have hquot_lt : Nat.card (G ⧸ Z₀) < Nat.card G := by
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₀
    rw [hZ₀_card] at hcard
    have hqpos : 0 < Nat.card (G ⧸ Z₀) := Nat.card_pos
    omega
  let π := QuotientGroup.mk' Z₀
  let Q : Sylow 2 (G ⧸ Z₀) := P.mapSurjective (QuotientGroup.mk'_surjective Z₀)
  have hQ : (Q : Subgroup (G ⧸ Z₀)) = (P : Subgroup G).map π :=
    Sylow.coe_mapSurjective (QuotientGroup.mk'_surjective Z₀) P
  have htQ : IsIsolatedInvolution Q (π t) := by
    refine ⟨show π t ∈ (Q : Subgroup (G ⧸ Z₀)) from hQ ▸ ⟨t, ht.1, rfl⟩,
      fun h1 ↦ ?_, by rw [← map_mul, ht.2.2.1, map_one], fun gbar hg ↦ ?_⟩
    · have htZ₀ : t ∈ Z₀ := (QuotientGroup.eq_one_iff t).mp h1
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp htZ₀
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      have hcast : (orderOf z₀ : ℤ) = 2 := by exact_mod_cast hz₀_ord
      rw [← zpow_mod_orderOf, hcast] at hk
      rcases hmod with h0 | h1'
      · rw [h0, zpow_zero] at hk; exact ht.2.1 hk.symm
      · rw [h1', zpow_one] at hk; exact hz₀_ne_t hk
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z₀ gbar
      change _ ∈ (Q : Subgroup (G ⧸ Z₀)) at hg
      rw [hQ] at hg
      rcases hg with ⟨p, hpP, hpeq⟩
      have hdiff : g * t * g⁻¹ * p⁻¹ ∈ Z₀ := by
        rw [← QuotientGroup.eq_one_iff]
        change π (g * t * g⁻¹ * p⁻¹) = 1
        rw [map_mul, map_inv]
        have : π (g * t * g⁻¹) = π p := by simpa [π, map_mul, map_inv] using hpeq.symm
        rw [this, mul_inv_cancel]
      have hgP : g * t * g⁻¹ ∈ P := by
        have heq : g * t * g⁻¹ = (g * t * g⁻¹ * p⁻¹) * p := by group
        rw [heq]
        exact P.mul_mem (hZ₀_le_P hdiff) hpP
      have hgt : g * t * g⁻¹ = t := ht.2.2.2 g hgP
      simpa [π, map_mul, map_inv] using congrArg π hgt
  have hZ := hIH (G ⧸ Z₀) hquot_lt Q (π t) htQ
  let L : Subgroup G := (Subgroup.piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀)).comap π
  have hL_norm : L.Normal := Subgroup.Normal.comap inferInstance π
  have hZ₀_le_L : Z₀ ≤ L := fun x hx ↦ by
    change π x ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀)
    have hx1 : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hx1]
    exact (Subgroup.piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀)).one_mem
  have hL_card : Nat.card L = 2 * Nat.card (Subgroup.piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀)) := by
    let φ : L →* Subgroup.piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀) :=
      { toFun := fun x ↦ ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b ↦ Subtype.ext (map_mul π a.1 b.1) }
    have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z₀ y
      exact ⟨⟨g, hy⟩, rfl⟩
    have hker_card : Nat.card φ.ker = 2 := by
      have heq : φ.ker = Z₀.subgroupOf L := by
        ext ⟨x, hx⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
        change (⟨π x, hx⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀)) = 1 ↔ x ∈ Z₀
        rw [Subtype.ext_iff]
        exact QuotientGroup.eq_one_iff x
      rw [heq]
      have e : Z₀.subgroupOf L ≃ Z₀ :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hZ₀_le_L x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e, hZ₀_card]
    have hquot_equiv : L ⧸ φ.ker ≃* Subgroup.piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀) :=
      QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr hquot_equiv.toEquiv, hker_card, mul_comm] at hcard
    exact hcard
  have hO_odd : ¬ 2 ∣ Nat.card (Subgroup.piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀)) := fun hdvd ↦
    (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀)))
      2 Nat.prime_two hdvd rfl
  obtain ⟨SL⟩ : Nonempty (Sylow 2 L) := inferInstance
  have hSL_card : Nat.card SL = 2 := by
    have hcard_SL := SL.card_eq_multiplicity
    have hfact : (Nat.card L).factorization 2 = 1 := by
      rw [hL_card, Nat.factorization_mul (by norm_num) Nat.card_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd hO_odd, add_zero]
    rw [hcard_SL, hfact, pow_one]
  have hSL_cyc : IsCyclic SL := isCyclic_of_prime_card hSL_card
  have hL_nilp : Group.IsPNilpotent 2 L := isPNilpotent_two_of_isCyclic_sylow SL hSL_cyc
  have hOL_bot : Subgroup.piCore ({2}ᶜ : Set ℕ) L = ⊥ := by
    have _ : ((Subgroup.piCore ({2}ᶜ : Set ℕ) L).map L.subtype).Normal :=
      @piCore_map_subtype_normal G _ ({2}ᶜ : Set ℕ) L hL_norm
    have hpi : IsPiGroup ({2}ᶜ : Set ℕ) ((Subgroup.piCore ({2}ᶜ : Set ℕ) L).map L.subtype) :=
      (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) L).map L.subtype
    have hle :
        (Subgroup.piCore ({2}ᶜ : Set ℕ) L).map L.subtype ≤ Subgroup.piCore ({2}ᶜ : Set ℕ) G :=
      Subgroup.le_piCore_of_isPiGroup hpi
    rw [hO, le_bot_iff] at hle
    rw [eq_bot_iff]
    intro x hx
    have hx1 : x.1 ∈ (⊥ : Subgroup G) := hle ▸ ⟨x, hx, rfl⟩
    exact Subtype.ext hx1
  have hL_2group : IsPGroup 2 L := by
    have hQ2 := Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hL_nilp
    have e : L ≃* L ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) L :=
      (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hOL_bot.symm)
    exact hQ2.of_injective e.toMonoidHom e.injective
  have hL_card2 : Nat.card L = 2 := by
    obtain ⟨k, hk⟩ := hL_2group.exists_card_eq
    have hfact : (Nat.card L).factorization 2 = 1 := by
      rw [hL_card, Nat.factorization_mul (by norm_num) Nat.card_pos.ne', Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd hO_odd, add_zero]
    rw [hk, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hfact
    rw [hk, hfact, pow_one]
  have hL_eq_Z₀ : L = Z₀ := by
    have hle : Z₀ ≤ L := hZ₀_le_L
    have hcard_eq : Nat.card Z₀ = Nat.card L := by rw [hZ₀_card, hL_card2]
    exact (Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge).symm
  apply hfail
  intro h
  have hmemL : t * (h * t * h⁻¹) ∈ L := by
    change π (t * (h * t * h⁻¹)) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) (G ⧸ Z₀)
    simpa [π, map_mul, map_inv] using hZ (π h)
  rw [hL_eq_Z₀] at hmemL
  have hsq : (t * (h * t * h⁻¹)) ^ 2 = 1 := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmemL
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, sq, hz₀_sq, one_zpow]
  have hdvd2 : orderOf (t * (h * t * h⁻¹)) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hodd : Odd (orderOf (t * (h * t * h⁻¹))) := ht.odd_orderOf_mul_conj h
  have hord1 : orderOf (t * (h * t * h⁻¹)) = 1 := by
    have hle := Nat.le_of_dvd (by norm_num) hdvd2
    have hpos : 0 < orderOf (t * (h * t * h⁻¹)) := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
    rw [Nat.odd_iff] at hodd
    omega
  rw [orderOf_eq_one_iff.mp hord1]
  exact (Subgroup.piCore ({2}ᶜ : Set ℕ) G).one_mem

/-! ### 4. Glauberman's Product Lemma and Character Identity on `B₀(G)` -/

/-- **Glauberman's Product Lemma**: in a minimal counterexample $(G, P, t)$, for any involution
$x \in P \setminus \{1, t\}$ and any $u \in t^G$, $v \in (t x)^G$, there exists
$y \in O_{2'}(C_G(x))$ such that $u v$ is $G$-conjugate to $x y$. -/
private lemma product_conj_mem_piCore_centralizer (ht : IsIsolatedInvolution P t)
    (hfail : ¬ ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G)
    (hIH : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → ZStarProperty H)
    {x : G} (hxP : x ∈ P) (hx1 : x ≠ 1) (hxsq : x * x = 1)
    {u v : G} (hu : IsConj u t) (hv : IsConj v (t * x)) :
    ∃ y : Subgroup.centralizer ({x} : Set G),
      y ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) (Subgroup.centralizer ({x} : Set G)) ∧
        IsConj (u * v) (x * y.1) := by
  have hZbot : Subgroup.center G = ⊥ := minimal_center_eq_bot ht hfail hIH
  have hcomm_tx : x * t = t * x := ht.comm_of_mem_sylow hxP
  have htx_sq : (t * x) * (t * x) = 1 := by
    calc (t * x) * (t * x) = t * (x * t) * x := by group
      _ = t * (t * x) * x := by rw [hcomm_tx]
      _ = (t * t) * (x * x) := by group
      _ = 1 := by rw [ht.2.2.1, hxsq, mul_one]
  obtain ⟨gu, hgu⟩ := isConj_iff.mp hu.symm
  obtain ⟨gv, hgv⟩ := isConj_iff.mp hv.symm
  have hu_sq : u * u = 1 := by
    rw [← hgu]
    calc (gu * t * gu⁻¹) * (gu * t * gu⁻¹) = gu * (t * t) * gu⁻¹ := by group
      _ = 1 := by rw [ht.2.2.1]; group
  have hv_sq : v * v = 1 := by
    rw [← hgv]
    calc (gv * (t * x) * gv⁻¹) * (gv * (t * x) * gv⁻¹) = gv * ((t * x) * (t * x)) * gv⁻¹ := by
          group
      _ = 1 := by rw [htx_sq]; group
  have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu_sq
  have hv_inv : v⁻¹ = v := inv_eq_of_mul_eq_one_right hv_sq
  have huv_even : Even (orderOf (u * v)) := by
    by_contra hnot
    obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp hnot
    have hconj_vu : ((u * v) ^ s)⁻¹ * v * (u * v) ^ s = u :=
      dihedral_conj_eq_of_pow_odd hu_sq hv_sq (hs ▸ pow_orderOf_eq_one (u * v))
    have htx_conj_t : IsConj (t * x) t :=
      hv.symm.trans ((isConj_iff.mpr ⟨((u * v) ^ s)⁻¹, by simpa using hconj_vu⟩).trans hu)
    obtain ⟨w, hw⟩ := isConj_iff.mp htx_conj_t.symm
    have htx_eq_t : t * x = t := hw ▸ ht.2.2.2 w (hw.symm ▸ P.mul_mem ht.1 hxP)
    exact hx1 (mul_left_cancel (htx_eq_t.trans (mul_one t).symm))
  obtain ⟨k, hk⟩ := huv_even
  have hk_pos : 0 < k := by
    have hpos : 0 < orderOf (u * v) := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
    omega
  set z : G := (u * v) ^ k
  have hz_ne1 : z ≠ 1 := by
    intro h1
    have hdvd : orderOf (u * v) ∣ k := orderOf_dvd_of_pow_eq_one h1
    have hle := Nat.le_of_dvd hk_pos hdvd
    omega
  have hz_sq : z * z = 1 := by
    dsimp only [z]
    rw [← pow_add, ← hk, pow_orderOf_eq_one]
  have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz_sq
  have hu_conj_uv : u * (u * v) * u⁻¹ = (u * v)⁻¹ := by
    rw [hu_inv, mul_inv_rev, hu_inv, hv_inv]
    calc u * (u * v) * u = (u * u) * v * u := by group
      _ = v * u := by rw [hu_sq, one_mul]
  have hv_conj_uv : v * (u * v) * v⁻¹ = (u * v)⁻¹ := by
    rw [hv_inv, mul_inv_rev, hu_inv, hv_inv]
    calc v * (u * v) * v = v * u * (v * v) := by group
      _ = v * u := by rw [hv_sq, mul_one]
  have hu_z : u * z = z * u := by
    have hconj : u * z * u⁻¹ = z := by
      calc u * (u * v) ^ k * u⁻¹ = (u * (u * v) * u⁻¹) ^ k := conj_pow.symm
        _ = ((u * v)⁻¹) ^ k := by rw [hu_conj_uv]
        _ = z⁻¹ := inv_pow (u * v) k
        _ = z := hz_inv
    calc u * z = (u * z * u⁻¹) * u := by group
      _ = z * u := by rw [hconj]
  have hv_z : v * z = z * v := by
    have hconj : v * z * v⁻¹ = z := by
      calc v * (u * v) ^ k * v⁻¹ = (v * (u * v) * v⁻¹) ^ k := conj_pow.symm
        _ = ((u * v)⁻¹) ^ k := by rw [hv_conj_uv]
        _ = z⁻¹ := inv_pow (u * v) k
        _ = z := hz_inv
    calc v * z = (v * z * v⁻¹) * v := by group
      _ = z * v := by rw [hconj]
  let C : Subgroup G := Subgroup.centralizer ({z} : Set G)
  have huC : u ∈ C := by
    rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hu_z.symm
  have hvC : v ∈ C := by
    rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]; exact hv_z.symm
  have hC_ne_top : C ≠ ⊤ := by
    intro htop
    have hz_cent : z ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ by
      have hgC : g ∈ C := htop ▸ Subgroup.mem_top g
      exact (Subgroup.mem_centralizer_iff.mp hgC z rfl).symm
    rw [hZbot] at hz_cent
    exact hz_ne1 hz_cent
  have hC_lt : Nat.card C < Nat.card G := by
    have hcard := Subgroup.card_mul_index C
    have hidx_gt1 : 1 < C.index := by
      have hne0 : C.index ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hcard; exact Nat.card_pos.ne' hcard.symm
      have hne1 : C.index ≠ 1 := fun h1 ↦ hC_ne_top (Subgroup.index_eq_one.mp h1)
      omega
    have hCpos : 0 < Nat.card C := Nat.card_pos
    nlinarith
  have hu_iso : IsIsolatedInvolution (gu • P) u := hgu ▸ ht.conj gu
  let uC : C := ⟨u, huC⟩
  have huC2 : IsPGroup 2 (Subgroup.zpowers uC) := by
    have hord : orderOf uC = 2 := by
      rw [← Subgroup.orderOf_coe]
      exact orderOf_eq_prime (by simpa [sq] using hu_sq) hu_iso.2.1
    exact IsPGroup.of_card (by rw [Nat.card_zpowers, hord]; exact (pow_one 2).symm)
  obtain ⟨QC, huQC⟩ := huC2.exists_le_sylow
  have hQC_iso : IsIsolatedInvolution QC uC :=
    hu_iso.subgroup C huC QC (huQC (Subgroup.mem_zpowers uC))
  have hZC := hIH C hC_lt QC uC hQC_iso ⟨v, hvC⟩
  have huv2_mem : (⟨(u * v) ^ 2, C.pow_mem (C.mul_mem huC hvC) 2⟩ : C) ∈
      Subgroup.piCore ({2}ᶜ : Set ℕ) C := by
    have heq : uC * (⟨v, hvC⟩ * uC * ⟨v, hvC⟩⁻¹) =
        ⟨(u * v) ^ 2, C.pow_mem (C.mul_mem huC hvC) 2⟩ := Subtype.ext <| by
      change u * (v * u * v⁻¹) = (u * v) ^ 2
      rw [hv_inv, sq]; group
    rwa [heq] at hZC
  have hk_odd : Odd k := by
    have hord2 : orderOf ((u * v) ^ 2) = k := by
      rw [orderOf_pow_of_dvd (by norm_num) (by rw [hk, ← two_mul]; exact dvd_mul_right 2 k),
        hk, ← two_mul, Nat.mul_div_cancel_left _ (by norm_num)]
    let uv2 : Subgroup.piCore ({2}ᶜ : Set ℕ) C :=
      ⟨⟨(u * v) ^ 2, C.pow_mem (C.mul_mem huC hvC) 2⟩, huv2_mem⟩
    have hord_pi : orderOf uv2 = k := by
      rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hord2]
    have hndvd : ¬ 2 ∣ k := fun h2 ↦
      (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) C).mem_of_prime_dvd_orderOf Nat.prime_two
        (g := uv2) (by rw [hord_pi]; exact h2) rfl
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨s, hs⟩ := hk_odd
  let y₀ : C := ⟨z * (u * v), C.mul_mem (by
    rw [Subgroup.mem_centralizer_iff]; intro w hw
    rw [Set.mem_singleton_iff.mp hw]) (C.mul_mem huC hvC)⟩
  have hy₀_mem : y₀ ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) C := by
    have heq : y₀ = (⟨(u * v) ^ 2, C.pow_mem (C.mul_mem huC hvC) 2⟩ : C) ^ (s + 1) :=
      Subtype.ext <| by
        change (u * v) ^ k * (u * v) = ((u * v) ^ 2) ^ (s + 1)
        calc (u * v) ^ k * (u * v) = (u * v) ^ (k + 1) := (pow_succ (u * v) k).symm
          _ = (u * v) ^ (2 * (s + 1)) := by congr 1; omega
          _ = ((u * v) ^ 2) ^ (s + 1) := pow_mul (u * v) 2 (s + 1)
    rw [heq]
    exact (Subgroup.piCore ({2}ᶜ : Set ℕ) C).pow_mem huv2_mem (s + 1)
  have huv_eq : u * v = z * y₀.1 := by
    change u * v = z * (z * (u * v))
    rw [← mul_assoc, hz_sq, one_mul]
  have huz_sq : (u * z) * (u * z) = 1 := by
    calc (u * z) * (u * z) = u * (z * u) * z := by group
      _ = u * (u * z) * z := by rw [← hu_z]
      _ = (u * u) * (z * z) := by group
      _ = 1 := by rw [hu_sq, hz_sq, mul_one]
  have huz_v : (u * z) * v = y₀.1 := by
    change (u * z) * v = z * (u * v)
    rw [hu_z, mul_assoc]
  have hy₀_odd : Odd (orderOf y₀.1) := by
    have hndvd : ¬ 2 ∣ orderOf (⟨y₀, hy₀_mem⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) C) := fun h2 ↦
      (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) C).mem_of_prime_dvd_orderOf Nat.prime_two h2 rfl
    have hord : orderOf (⟨y₀, hy₀_mem⟩ : Subgroup.piCore ({2}ᶜ : Set ℕ) C) = orderOf y₀.1 := by
      rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe]
    rw [hord] at hndvd
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨r, hr⟩ := hy₀_odd
  have huz_conj_v : IsConj (u * z) v := by
    have hpow : ((u * z) * v) ^ (2 * r + 1) = 1 := by
      rw [huz_v, ← hr, pow_orderOf_eq_one]
    have hconj := dihedral_conj_eq_of_pow_odd huz_sq hv_sq hpow
    exact (isConj_iff.mpr ⟨(((u * z) * v) ^ r)⁻¹, by
      have : (((u * z) * v) ^ r)⁻¹ * v * (((u * z) * v) ^ r)⁻¹⁻¹ = u * z := by
        simpa using hconj
      exact this⟩).symm
  -- Conjugate `u ↦ t` via `gu⁻¹`, then conjugate `t * z₁ ~ t * x` inside `C_G(t)`
  set z₁ : G := gu⁻¹ * z * gu
  have hgu_u : gu⁻¹ * u * gu = t := by rw [← hgu]; group
  have hz₁_cent : z₁ ∈ Subgroup.centralizer ({t} : Set G) := by
    rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
    dsimp only [z₁]
    rw [← hgu_u]
    calc (gu⁻¹ * u * gu) * (gu⁻¹ * z * gu) = gu⁻¹ * (u * z) * gu := by group
      _ = gu⁻¹ * (z * u) * gu := by rw [hu_z]
      _ = (gu⁻¹ * z * gu) * (gu⁻¹ * u * gu) := by group
  have htz₁_conj_tx : IsConj (t * z₁) (t * x) := by
    have h1 : IsConj (t * z₁) (u * z) := by
      refine (isConj_iff.mpr ⟨gu⁻¹, ?_⟩).symm
      calc gu⁻¹ * (u * z) * (gu⁻¹)⁻¹ = (gu⁻¹ * u * gu) * (gu⁻¹ * z * gu) := by group
        _ = t * z₁ := by rw [hgu_u]
    exact h1.trans (huz_conj_v.trans hv)
  have ht_cent : t ∈ Subgroup.centralizer ({t} : Set G) := by
    rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
  have hx_cent : x ∈ Subgroup.centralizer ({t} : Set G) := ht.sylow_le_centralizer hxP
  have hconj_Ct := (ht.isConj_centralizer_iff
    ⟨t * z₁, (Subgroup.centralizer {t}).mul_mem ht_cent hz₁_cent⟩
    ⟨t * x, (Subgroup.centralizer {t}).mul_mem ht_cent hx_cent⟩).mp htz₁_conj_tx
  obtain ⟨d, hd⟩ := isConj_iff.mp hconj_Ct
  have hd_t : d.1 * t * d.1⁻¹ = t := by
    have hc := Subgroup.mem_centralizer_iff.mp d.2 t rfl
    calc d.1 * t * d.1⁻¹ = (t * d.1) * d.1⁻¹ := by rw [← hc]
      _ = t := by group
  have hdz₁ : d.1 * z₁ * d.1⁻¹ = x := by
    have hval : d.1 * (t * z₁) * d.1⁻¹ = t * x := congrArg Subtype.val hd
    have h1 : t * (d.1 * z₁ * d.1⁻¹) = t * x := by
      calc t * (d.1 * z₁ * d.1⁻¹) = (d.1 * t * d.1⁻¹) * (d.1 * z₁ * d.1⁻¹) := by rw [hd_t]
        _ = d.1 * (t * z₁) * d.1⁻¹ := by group
        _ = t * x := hval
    exact mul_left_cancel h1
  set h : G := d.1 * gu⁻¹
  have hh_z : h * z * h⁻¹ = x := by
    calc (d.1 * gu⁻¹) * z * (d.1 * gu⁻¹)⁻¹ = d.1 * (gu⁻¹ * z * gu) * d.1⁻¹ := by group
      _ = x := hdz₁
  let φ : C ≃* Subgroup.centralizer ({x} : Set G) :=
    { toFun := fun c ↦ ⟨h * c.1 * h⁻¹, by
        rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw, ← hh_z]
        have hc := Subgroup.mem_centralizer_iff.mp c.2 z rfl
        calc (h * z * h⁻¹) * (h * c.1 * h⁻¹) = h * (z * c.1) * h⁻¹ := by group
          _ = h * (c.1 * z) * h⁻¹ := by rw [hc]
          _ = (h * c.1 * h⁻¹) * (h * z * h⁻¹) := by group⟩
      invFun := fun c ↦ ⟨h⁻¹ * c.1 * h, by
        rw [Subgroup.mem_centralizer_iff]; intro w hw; rw [Set.mem_singleton_iff.mp hw]
        have hh_x : h⁻¹ * x * h = z := by rw [← hh_z]; group
        rw [← hh_x]
        have hc := Subgroup.mem_centralizer_iff.mp c.2 x rfl
        calc (h⁻¹ * x * h) * (h⁻¹ * c.1 * h) = h⁻¹ * (x * c.1) * h := by group
          _ = h⁻¹ * (c.1 * x) * h := by rw [hc]
          _ = (h⁻¹ * c.1 * h) * (h⁻¹ * x * h) := by group⟩
      left_inv := fun c ↦ Subtype.ext (by group)
      right_inv := fun c ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext <| by
        change h * (a.1 * b.1) * h⁻¹ = (h * a.1 * h⁻¹) * (h * b.1 * h⁻¹)
        group }
  have hφy : φ y₀ ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) (Subgroup.centralizer ({x} : Set G)) := by
    rw [← MulEquiv.map_piCore φ ({2}ᶜ : Set ℕ)]
    exact ⟨y₀, hy₀_mem, rfl⟩
  refine ⟨φ y₀, hφy, isConj_iff.mpr ⟨h, ?_⟩⟩
  calc h * (u * v) * h⁻¹ = h * (z * y₀.1) * h⁻¹ := by rw [huv_eq]
    _ = (h * z * h⁻¹) * (h * y₀.1 * h⁻¹) := by group
    _ = x * (φ y₀).1 := by rw [hh_z]; rfl

/-- **Character identity on `B₀(G)`**: for any involution $x \in P \setminus \{1, t\}$ and any
$\chi \in \mathrm{Irr}(B_0(G))$, $\chi(t) \chi(t x) = \chi(1) \chi(x)$. -/
private lemma principalBlock_character_mul_eq (ht : IsIsolatedInvolution P t)
    (hfail : ¬ ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G)
    (hIH : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → ZStarProperty H)
    [Invertible (Nat.card G : ZStarField)]
    {x : G} (hxP : x ∈ P) (hx1 : x ≠ 1) (hxsq : x * x = 1)
    {i : Fin (Nat.card (ConjClasses G))} (hi : inPrincipalTwoBlock i) :
    TauCeti.irreducibleCharacter ZStarField i t *
        TauCeti.irreducibleCharacter ZStarField i (t * x) =
      TauCeti.irreducibleCharacter ZStarField i 1 *
        TauCeti.irreducibleCharacter ZStarField i x := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let ρ := TauCeti.irreducibleRepresentation ZStarField i
  let C₁ : ConjClasses G := ConjClasses.mk t
  let C₂ : ConjClasses G := ConjClasses.mk (t * x)
  let K₁ : Subalgebra.center ZStarField (MonoidAlgebra ZStarField G) := TauCeti.classSumCenter C₁
  let K₂ : Subalgebra.center ZStarField (MonoidAlgebra ZStarField G) := TauCeti.classSumCenter C₂
  have hx2 : IsPGroup 2 (Subgroup.zpowers x) := by
    have hord : orderOf x = 2 := orderOf_eq_prime (by simpa [sq] using hxsq) hx1
    exact IsPGroup.of_card (by rw [Nat.card_zpowers, hord]; exact (pow_one 2).symm)
  -- Side 1: trace via central character
  have htr_lhs : LinearMap.trace ZStarField _ (ρ.asAlgebraHom ((K₁ * K₂ : Subalgebra.center _ _) :
        MonoidAlgebra ZStarField G)) * ρ.character 1 =
      (Nat.card C₁.carrier : ZStarField) * (Nat.card C₂.carrier : ZStarField) *
        (ρ.character t * ρ.character (t * x)) := by
    rw [TauCeti.Representation.trace_asAlgebraHom_center, map_mul, ← ρ.char_one]
    have h1 := TauCeti.Representation.centralCharacter_classSumCenter_mul_character_one ρ
      (C := C₁) (g := t) rfl
    have h2 := TauCeti.Representation.centralCharacter_classSumCenter_mul_character_one ρ
      (C := C₂) (g := t * x) rfl
    calc (TauCeti.Representation.centralCharacter ρ K₁ *
            TauCeti.Representation.centralCharacter ρ K₂ * ρ.character 1) * ρ.character 1
        = (TauCeti.Representation.centralCharacter ρ K₁ * ρ.character 1) *
            (TauCeti.Representation.centralCharacter ρ K₂ * ρ.character 1) := by ring
      _ = ((Nat.card C₁.carrier : ZStarField) * ρ.character t) *
            ((Nat.card C₂.carrier : ZStarField) * ρ.character (t * x)) := by rw [h1, h2]
      _ = (Nat.card C₁.carrier : ZStarField) * (Nat.card C₂.carrier : ZStarField) *
            (ρ.character t * ρ.character (t * x)) := by ring
  -- Side 2: trace via Product Lemma + Corollary (C1)
  have htr_rhs : LinearMap.trace ZStarField _ (ρ.asAlgebraHom ((K₁ * K₂ : Subalgebra.center _ _) :
        MonoidAlgebra ZStarField G)) =
      (Nat.card C₁.carrier : ZStarField) * (Nat.card C₂.carrier : ZStarField) * ρ.character x := by
    have hprod : ((K₁ * K₂ : Subalgebra.center _ _) : MonoidAlgebra ZStarField G) =
        ∑ u : C₁.carrier, ∑ v : C₂.carrier, MonoidAlgebra.of ZStarField G (u.1 * v.1) := by
      rw [Subalgebra.coe_mul, TauCeti.classSumCenter_coe, TauCeti.classSumCenter_coe,
        TauCeti.classSum_eq_sum, TauCeti.classSum_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ (MonoidAlgebra.of ZStarField G).map_mul u.1 v.1 |>.symm
    rw [hprod, map_sum, map_sum]
    have hinner : ∀ u : C₁.carrier,
        LinearMap.trace ZStarField _ (ρ.asAlgebraHom (∑ v : C₂.carrier,
            MonoidAlgebra.of ZStarField G (u.1 * v.1))) =
          (Nat.card C₂.carrier : ZStarField) * ρ.character x := fun u ↦ by
      rw [map_sum, map_sum]
      have hterm : ∀ v : C₂.carrier,
          LinearMap.trace ZStarField _
              (ρ.asAlgebraHom (MonoidAlgebra.of ZStarField G (u.1 * v.1))) = ρ.character x := by
        intro v
        have hact : ρ.asAlgebraHom (MonoidAlgebra.of ZStarField G (u.1 * v.1)) = ρ (u.1 * v.1) := by
          simp [MonoidAlgebra.of_apply]
        rw [hact]
        change ρ.character (u.1 * v.1) = ρ.character x
        have hu_conj : IsConj u.1 t :=
          ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp u.2)
        have hv_conj : IsConj v.1 (t * x) :=
          ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp v.2)
        obtain ⟨y, hy, hconj⟩ :=
          product_conj_mem_piCore_centralizer ht hfail hIH hxP hx1 hxsq hu_conj hv_conj
        have hchar_conj : ρ.character (u.1 * v.1) = ρ.character (x * y.1) := by
          obtain ⟨w, hw⟩ := isConj_iff.mp hconj
          rw [← hw, ρ.char_conj]
        rw [hchar_conj, TauCeti.character_irreducibleRepresentation]
        exact irreducibleCharacter_mul_of_mem_piCore_centralizer hx2 hy hi
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card, mul_assoc]
  rw [htr_rhs] at htr_lhs
  have hC₁_ne : (Nat.card C₁.carrier : ZStarField) ≠ 0 := by
    have _ : Nonempty C₁.carrier := ⟨⟨t, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hC₂_ne : (Nat.card C₂.carrier : ZStarField) ≠ 0 := by
    have _ : Nonempty C₂.carrier := ⟨⟨t * x, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcancel : ρ.character t * ρ.character (t * x) = ρ.character 1 * ρ.character x := by
    apply mul_left_cancel₀ (mul_ne_zero hC₁_ne hC₂_ne)
    rw [← htr_lhs]; ring
  dsimp only [ρ] at hcancel
  simpa only [TauCeti.character_irreducibleRepresentation] using hcancel

/-! ### 5. Unique Involution and Generalized Quaternion Sylow $2$-Subgroup -/

/-- In a minimal counterexample $(G, P, t)$ to the $Z^*$-property, $t$ is the unique involution of
$P$. -/
theorem minimal_unique_involution (ht : IsIsolatedInvolution P t)
    (hfail : ¬ ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G)
    (hIH : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → ZStarProperty H)
    {z : G} (hzP : z ∈ P) (hz1 : z ≠ 1) (hzsq : z * z = 1) : z = t := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Invertible (Nat.card G : ZStarField) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hnc : Subgroup.normalClosure ({t} : Set G) = ⊤ :=
    minimal_normalClosure_eq_top ht hfail hIH
  by_contra hzt
  -- Construct `G₀ := ⟨t * g t g⁻¹ | g ∈ G⟩ ⊴ G` of index ≤ 2, and pick `x ∈ {z, t * z} ∩ G₀`.
  let G₀ : Subgroup G := Subgroup.closure {w : G | ∃ g : G, w = t * (g * t * g⁻¹)}
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht.2.2.1
  have hG₀_norm : G₀.Normal := by
    refine ⟨fun w hw h ↦ ?_⟩
    induction hw using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      have h1 : t * (h * t * h⁻¹) ∈ G₀ := Subgroup.subset_closure ⟨h, rfl⟩
      have h2 : t * ((h * g) * t * (h * g)⁻¹) ∈ G₀ := Subgroup.subset_closure ⟨h * g, rfl⟩
      have heq : h * (t * (g * t * g⁻¹)) * h⁻¹ =
          (t * (h * t * h⁻¹))⁻¹ * (t * ((h * g) * t * (h * g)⁻¹)) := by
        rw [mul_inv_rev, ht_inv]
        calc h * (t * (g * t * g⁻¹)) * h⁻¹
            = h * t * h⁻¹ * (t * t) * h * g * t * g⁻¹ * h⁻¹ := by rw [ht.2.2.1]; group
          _ = (h * t * h⁻¹)⁻¹ * t * (t * (h * g * t * (h * g)⁻¹)) := by
              have : (h * t * h⁻¹)⁻¹ = h * t * h⁻¹ := by
                rw [mul_inv_rev, mul_inv_rev, inv_inv, ht_inv]; group
              rw [this]; group
      rw [heq]
      exact G₀.mul_mem (G₀.inv_mem h1) h2
    | one => simp
    | mul a b _ _ iha ihb =>
      have : h * (a * b) * h⁻¹ = (h * a * h⁻¹) * (h * b * h⁻¹) := by group
      rw [this]; exact G₀.mul_mem iha ihb
    | inv a _ iha =>
      have : h * a⁻¹ * h⁻¹ = (h * a * h⁻¹)⁻¹ := by group
      rw [this]; exact G₀.inv_mem iha
  have hG₀_sup : G₀ ⊔ Subgroup.zpowers t = ⊤ := by
    have hconj_in : ∀ g : G, g * t * g⁻¹ ∈ G₀ ⊔ Subgroup.zpowers t := fun g ↦ by
      have h1 : t * (g * t * g⁻¹) ∈ G₀ := Subgroup.subset_closure ⟨g, rfl⟩
      have heq : g * t * g⁻¹ = t * (t * (g * t * g⁻¹)) := by
        rw [← mul_assoc, ht.2.2.1, one_mul]
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers t))
        (Subgroup.mem_sup_left h1)
    have hsub_le : Subgroup.normalClosure ({t} : Set G) ≤ G₀ ⊔ Subgroup.zpowers t := by
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro y hy
      obtain ⟨a, ha, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      rw [Set.mem_singleton_iff.mp ha] at hconj
      obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
      exact hconj_in g
    rw [eq_top_iff, ← hnc]
    exact hsub_le
  have hmem_G₀_or : ∀ g : G, g ∈ G₀ ∨ t * g ∈ G₀ := fun g ↦ by
    have hg : g ∈ Subgroup.zpowers t ⊔ G₀ := by
      rw [sup_comm, hG₀_sup]; trivial
    obtain ⟨w, hw, k, hk, rfl⟩ := exists_mul_of_mem_sup_normal_right (Subgroup.zpowers t) G₀ hg
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    have hord_t : orderOf t = 2 := orderOf_eq_prime (by simpa [sq] using ht.2.2.1) ht.2.1
    have hcast : (orderOf t : ℤ) = 2 := by exact_mod_cast hord_t
    rw [← zpow_mod_orderOf, hcast]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · left; simpa [h0] using hk
    · right; rw [h1, zpow_one, ← mul_assoc, ht.2.2.1, one_mul]; exact hk
  have hx_exists : ∃ x : G, x ∈ P ∧ x ∈ G₀ ∧ x ≠ 1 ∧ x ≠ t ∧ x * x = 1 := by
    rcases hmem_G₀_or z with hzG₀ | htzG₀
    · exact ⟨z, hzP, hzG₀, hz1, hzt, hzsq⟩
    · refine ⟨t * z, P.mul_mem ht.1 hzP, htzG₀, fun h1 ↦ hzt ?_, fun h2 ↦ hz1 ?_, ?_⟩
      · calc z = t * (t * z) := by rw [← mul_assoc, ht.2.2.1, one_mul]
          _ = t := by rw [h1, mul_one]
      · exact mul_left_cancel (h2.trans (mul_one t).symm)
      · have hc := ht.comm_of_mem_sylow hzP
        calc (t * z) * (t * z) = t * (z * t) * z := by group
          _ = t * (t * z) * z := by rw [hc]
          _ = (t * t) * (z * z) := by group
          _ = 1 := by rw [ht.2.2.1, hzsq, mul_one]
  obtain ⟨x, hxP, hxG₀, hx1, hxt, hxsq⟩ := hx_exists
  have htxP : t * x ∈ P := P.mul_mem ht.1 hxP
  have htx1 : t * x ≠ 1 := fun h1 ↦ hxt <| by
    calc x = t * (t * x) := by rw [← mul_assoc, ht.2.2.1, one_mul]
      _ = t := by rw [h1, mul_one]
  have htxsq : (t * x) * (t * x) = 1 := by
    have hc := ht.comm_of_mem_sylow hxP
    calc (t * x) * (t * x) = t * (x * t) * x := by group
      _ = t * (t * x) * x := by rw [hc]
      _ = (t * t) * (x * x) := by group
      _ = 1 := by rw [ht.2.2.1, hxsq, mul_one]
  have hval_B₀ : ∀ i : Fin (Nat.card (ConjClasses G)), inPrincipalTwoBlock i →
      TauCeti.irreducibleCharacter ZStarField i x = 0 ∨
        TauCeti.irreducibleCharacter ZStarField i x =
          TauCeti.irreducibleCharacter ZStarField i 1 := by
    intro i hi
    by_cases h0 : TauCeti.irreducibleCharacter ZStarField i x = 0
    · exact Or.inl h0
    · right
      have h1 := principalBlock_character_mul_eq ht hfail hIH hxP hx1 hxsq hi
      have h2 := principalBlock_character_mul_eq ht hfail hIH htxP htx1 htxsq hi
      have httx : t * (t * x) = x := by rw [← mul_assoc, ht.2.2.1, one_mul]
      rw [httx] at h2
      have hdiff : (TauCeti.irreducibleCharacter ZStarField i 1 ^ 2 -
          TauCeti.irreducibleCharacter ZStarField i t ^ 2) *
            TauCeti.irreducibleCharacter ZStarField i x = 0 := by
        calc (TauCeti.irreducibleCharacter ZStarField i 1 ^ 2 -
                TauCeti.irreducibleCharacter ZStarField i t ^ 2) *
                TauCeti.irreducibleCharacter ZStarField i x
            = TauCeti.irreducibleCharacter ZStarField i 1 *
                (TauCeti.irreducibleCharacter ZStarField i 1 *
                  TauCeti.irreducibleCharacter ZStarField i x) -
              TauCeti.irreducibleCharacter ZStarField i t *
                (TauCeti.irreducibleCharacter ZStarField i t *
                  TauCeti.irreducibleCharacter ZStarField i x) := by ring
          _ = TauCeti.irreducibleCharacter ZStarField i 1 *
                (TauCeti.irreducibleCharacter ZStarField i t *
                  TauCeti.irreducibleCharacter ZStarField i (t * x)) -
              TauCeti.irreducibleCharacter ZStarField i t *
                (TauCeti.irreducibleCharacter ZStarField i 1 *
                  TauCeti.irreducibleCharacter ZStarField i (t * x)) := by rw [← h1, h2]
          _ = 0 := by ring
      have hsq_eq : TauCeti.irreducibleCharacter ZStarField i 1 ^ 2 =
          TauCeti.irreducibleCharacter ZStarField i t ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right h0)
      have hpm : TauCeti.irreducibleCharacter ZStarField i t =
            TauCeti.irreducibleCharacter ZStarField i 1 ∨
          TauCeti.irreducibleCharacter ZStarField i t =
            -TauCeti.irreducibleCharacter ZStarField i 1 := by
        have hfac : (TauCeti.irreducibleCharacter ZStarField i t -
            TauCeti.irreducibleCharacter ZStarField i 1) *
            (TauCeti.irreducibleCharacter ZStarField i t +
              TauCeti.irreducibleCharacter ZStarField i 1) = 0 := by
          calc (TauCeti.irreducibleCharacter ZStarField i t -
                  TauCeti.irreducibleCharacter ZStarField i 1) *
                (TauCeti.irreducibleCharacter ZStarField i t +
                  TauCeti.irreducibleCharacter ZStarField i 1)
              = TauCeti.irreducibleCharacter ZStarField i t ^ 2 -
                  TauCeti.irreducibleCharacter ZStarField i 1 ^ 2 := by ring
            _ = 0 := by rw [hsq_eq, sub_self]
        rcases mul_eq_zero.mp hfac with hm | hp
        · exact Or.inl (sub_eq_zero.mp hm)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hp)
      let ρ := TauCeti.irreducibleRepresentation ZStarField i
      have hρt_pm : ρ t = 1 ∨ ρ t = -1 := by
        rw [← TauCeti.character_irreducibleRepresentation] at hpm
        rcases hpm with hpos | hneg
        · exact Or.inl ((character_eq_character_one_iff_of_involution ρ ht.2.2.1).mp hpos)
        · exact Or.inr ((character_eq_neg_character_one_iff_of_involution ρ ht.2.2.1).mp hneg)
      have hG₀_ker : G₀ ≤ ρ.ker := by
        rw [Subgroup.closure_le]
        rintro w ⟨g, rfl⟩
        change ρ (t * (g * t * g⁻¹)) = 1
        have hgg : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        rw [map_mul, map_mul, map_mul]
        rcases hρt_pm with h1 | hm1
        · rw [h1, mul_one, one_mul, hgg]
        · simp [hm1, hgg]
      have hρx : ρ x = 1 := hG₀_ker hxG₀
      rw [← TauCeti.character_irreducibleRepresentation, Representation.character,
        Representation.character, hρx, map_one ρ]
  -- Apply Corollary (C3) at the involution `x`: sum over `B₀(G)` is `0`, yet ≥ 1 as a nat sum!
  have hx_ord2 : 2 ∣ orderOf x := by
    have hord : orderOf x = 2 := orderOf_eq_prime (p := 2) (by simpa [sq] using hxsq) hx1
    rw [hord]
  have hC3 := sum_irreducibleCharacter_one_mul_eq_zero_of_even_orderOf (G := G) hx_ord2
  let _ : DecidablePred (inPrincipalTwoBlock (G := G)) := Classical.decPred _
  let B₀ := Finset.univ.filter (inPrincipalTwoBlock (G := G))
  have hsum_nat :
      ∑ i ∈ B₀, TauCeti.irreducibleCharacter ZStarField i 1 *
          TauCeti.irreducibleCharacter ZStarField i x =
        ((∑ i ∈ B₀, if TauCeti.irreducibleCharacter ZStarField i x = 0 then 0
            else TauCeti.characterDegree ZStarField i ^ 2 : ℕ) : ZStarField) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiB : inPrincipalTwoBlock i := (Finset.mem_filter.mp hi).2
    rcases hval_B₀ i hiB with h0 | h1
    · simp [h0]
    · have hne : TauCeti.irreducibleCharacter ZStarField i x ≠ 0 := by
        rw [h1, TauCeti.irreducibleCharacter_one]
        exact Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ZStarField i).ne'
      rw [ite_eq_right hne, h1, TauCeti.irreducibleCharacter_one, Nat.cast_pow, sq]
  have hC3' : ∑ i ∈ B₀, TauCeti.irreducibleCharacter ZStarField i 1 *
      TauCeti.irreducibleCharacter ZStarField i x = 0 := by
    convert hC3
  rw [hsum_nat] at hC3'
  have hnat0 : ∑ i ∈ B₀, (if TauCeti.irreducibleCharacter ZStarField i x = 0 then 0
      else TauCeti.characterDegree ZStarField i ^ 2) = 0 := Nat.cast_eq_zero.mp hC3'
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one (G := G) ZStarField
  have hi₀_B₀ : i₀ ∈ B₀ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, inPrincipalTwoBlock_of_irreducibleCharacter_eq_one hi₀⟩
  have hterm0 : (if TauCeti.irreducibleCharacter ZStarField i₀ x = 0 then 0
      else TauCeti.characterDegree ZStarField i₀ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff.mp hnat0) i₀ hi₀_B₀
  have hi₀_x : TauCeti.irreducibleCharacter ZStarField i₀ x = 1 := congrFun hi₀ x
  rw [ite_eq_right (by rw [hi₀_x]; exact one_ne_zero)] at hterm0
  have hpos := TauCeti.characterDegree_pos ZStarField i₀
  nlinarith

/-- In a minimal counterexample $(G, P, t)$ to the $Z^*$-property, $P$ is a generalized quaternion
group `QuaternionGroup (2 ^ (m - 1))` for some $m \ge 2$. -/
theorem minimal_quaternion_sylow (ht : IsIsolatedInvolution P t)
    (hfail : ¬ ∀ h : G, t * (h * t * h⁻¹) ∈ Subgroup.piCore ({2}ᶜ : Set ℕ) G)
    (hIH : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → ZStarProperty H) :
    ∃ m : ℕ, 2 ≤ m ∧ Nonempty (QuaternionGroup (2 ^ (m - 1)) ≃* P) := by
  have huniq : ∀ x y : P, orderOf x = 2 → orderOf y = 2 → x = y := fun x y hx hy ↦ by
    have hxt : x.1 = t := minimal_unique_involution ht hfail hIH x.2
      (fun h1 ↦ by
        have hx1 : x = 1 := Subtype.ext h1
        rw [hx1, orderOf_one] at hx; omega)
      (by
        have hsq : x * x = 1 := by
          calc x * x = x ^ 2 := (sq x).symm
            _ = x ^ orderOf x := by rw [hx]
            _ = 1 := pow_orderOf_eq_one x
        exact congrArg Subtype.val hsq)
    have hyt : y.1 = t := minimal_unique_involution ht hfail hIH y.2
      (fun h1 ↦ by
        have hy1 : y = 1 := Subtype.ext h1
        rw [hy1, orderOf_one] at hy; omega)
      (by
        have hsq : y * y = 1 := by
          calc y * y = y ^ 2 := (sq y).symm
            _ = y ^ orderOf y := by rw [hy]
            _ = 1 := pow_orderOf_eq_one y
        exact congrArg Subtype.val hsq)
    exact Subtype.ext (hxt.trans hyt.symm)
  rcases isCyclic_or_quaternion_of_unique_involution P.isPGroup huniq with hcyc | hquat
  · exfalso
    have hnilp : Group.IsPNilpotent 2 G := isPNilpotent_two_of_isCyclic_sylow P hcyc
    have hO : Subgroup.piCore ({2}ᶜ : Set ℕ) G = ⊥ := minimal_piCore_eq_bot ht hfail hIH
    have hG2 : IsPGroup 2 G := by
      have hQ2 := Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hnilp
      have e : G ≃* G ⧸ Subgroup.piCore ({2}ᶜ : Set ℕ) G :=
        (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hO.symm)
      exact hQ2.of_injective e.toMonoidHom e.injective
    have htop2 : IsPGroup 2 (⊤ : Subgroup G) := fun ⟨g, _⟩ ↦ by
      obtain ⟨k, hk⟩ := hG2 g
      exact ⟨k, Subtype.ext hk⟩
    have hPtop : (P : Subgroup G) = ⊤ := (P.maximal_isPGroup.eq_of_ge htop2 le_top).symm
    apply hfail
    intro h
    have hhP : h ∈ (P : Subgroup G) := hPtop ▸ Subgroup.mem_top h
    have hcomm : h * t = t * h := ht.comm_of_mem_sylow hhP
    have h1 : t * (h * t * h⁻¹) = 1 := by
      calc t * (h * t * h⁻¹) = t * ((t * h) * h⁻¹) := by rw [hcomm]
        _ = t * t := by group
        _ = 1 := ht.2.2.1
    rw [h1]
    exact (Subgroup.piCore ({2}ᶜ : Set ℕ) G).one_mem
  · exact hquat

end MinimalCounterexample

end PraegerSocle

