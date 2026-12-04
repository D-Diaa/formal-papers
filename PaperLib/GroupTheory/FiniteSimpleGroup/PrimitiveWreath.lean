module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types
public import PaperLib.GroupTheory.FiniteSimpleGroup.ScottLemma
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Affine Groups, Twisted Wreath Products, and Primitive Wreath Embeddings

This module develops the group constructions and (under standard Lean axioms) permutation-group
embedding theorems
underlying the Liebeck–Praeger–Saxl O'Nan–Scott classification:

1. **Affine general linear groups and twisted wreath products**:
   $\mathrm{AGL}_R(V) = V \rtimes \mathrm{GL}_R(V)$ (`AffineGeneralLinearGroup`,
   `semidirectSubgroup`, `IsIrreducibleLinearSubgroup`) and B. H. Neumann's twisted wreath product
   $T \;\mathrm{twr}_\varphi\; P = B_\varphi \rtimes P$ (`twistedWreathBase`, `twistedWreathConj`,
   `TwistedWreathProduct`, `TwistedWreathProduct.instMulActionBase`).
2. **Unified Krasner–Kaloujnine primitive wreath embedding
   (`MulAction.exists_primitive_wreath_embedding`)**: embeds a finite faithful primitive action
   whose transitive normal subgroup $M \simeq^* S^m$ ($m \ge 2$) has product-type stabilizer
   $M_{\omega_0} = \prod_i R_i$ into a wreath product $H \wr \mathrm{Sym}(m)$ acting primitively
   on $\mathrm{Fin}(d)$ with exact base-factor correspondence, handling types $\mathrm{PA}$,
   $\mathrm{CD}$, and $\mathrm{HC}$ simultaneously.
3. **Structural case builders**: primitive coordinate permutation for simple diagonal actions
   (`Subgroup.isPreprimitive_coordPermHom_of_fullDiagonal`), equivariant block partitions for
   compound diagonal actions (`MulAction.exists_blockEquiv_of_invariant_setoid`), outer-automorphism
   embeddings for two minimal normal subgroups (`MulAction.exists_inj_outAut_of_two_minimalNormal`),
   affine semidirect realizations (`MulAction.exists_agl_semidirect_of_elementaryAbelian_socle`),
   and twisted wreath realizations (`MulAction.exists_twistedWreath_equiv_of_regular_finPi_socle`).
4. **Type-uniqueness invariants**: minimal normality of an almost simple socle and the
   diagonal-stabilizer separation distinguishing product action $\mathrm{PA}$ from $\mathrm{SD}$
   and $\mathrm{CD}$.

## Main declarations

- `AffineGeneralLinearGroup`, `AffineGeneralLinearGroup.linearHom`,
  `AffineGeneralLinearGroup.semidirectSubgroup`,
  `AffineGeneralLinearGroup.semidirectSubgroupBotMulEquiv`,
  `AffineGeneralLinearGroup.IsIrreducibleLinearSubgroup`.
- `twistedWreathBase`, `twistedWreathShiftEquiv`, `twistedWreathConj`, `TwistedWreathProduct`,
  `TwistedWreathProduct.instMulActionBase`, `TwistedWreathProduct.isRegular_inl_range`,
  `TwistedWreathProduct.faithfulSMul_iff_injective`.
- `MulAction.exists_primitive_wreath_embedding`: unified Krasner–Kaloujnine wreath embedding.
-/

@[expose] public section

/-! ### 2. Unified Krasner–Kaloujnine primitive wreath embedding -/

namespace MulAction

section PrimitiveWreathEmbedding

/-- **Krasner–Kaloujnine primitive wreath embedding**: if finite faithful primitive $(G, \Omega)$
has a transitive normal subgroup $M \simeq^* S^m$ ($m \ge 2$) whose $G$-conjugation permutes the
$m$ factors transitively via $\pi \colon G \to \mathrm{Sym}(m)$ (trivial on $M$) and whose
basepoint stabilizer $M_{\omega_0}$ is a Cartesian product $\prod_i R_i$ with $R_0 < S$, then
$(G, \Omega)$ embeds permutationally into a wreath product $H \wr \mathrm{Sym}(m)$ acting on
$\mathrm{Fin}(m) \to \mathrm{Fin}(d)$ with $H \le \mathrm{Sym}(d)$ primitive ($d = [S : R_0] \ge 2$)
and an exact factor homomorphism $\varphi_0 \colon S \to H$ matching $M$ with the base group. -/
theorem exists_primitive_wreath_embedding {G Ω S : Type*} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω]
    [Group S] (ω₀ : Ω) {M : Subgroup G} [hMnorm : M.Normal] (hMtr : IsPretransitive M Ω)
    {m : ℕ} (hm : 2 ≤ m) (e : M ≃* (Fin m → S))
    (π : G →* Equiv.Perm (Fin m)) (hπ_tr : IsPretransitive π.range (Fin m))
    (hπ_M : ∀ b : M, π b.1 = 1) (α : G → Fin m → MulAut S)
    (hconj : ∀ (g : G) (b : M) (i : Fin m),
      e ⟨g * b.1 * g⁻¹, hMnorm.conj_mem b.1 b.2 g⟩ (π g i) = α g i (e b i))
    (R : Fin m → Subgroup S) (hR_ne_top : R ⟨0, by omega⟩ ≠ ⊤)
    (hstab : ∀ b : M, b.1 ∈ stabilizer G ω₀ ↔ ∀ i : Fin m, e b i ∈ R i) :
    ∃ (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d)))
      (G' : Subgroup (TauCeti.WreathProduct H (Fin m)))
      (eG : G ≃* G') (eΩ : Ω ≃ (Fin m → Fin d)) (φ₀ : S →* H),
      2 ≤ d ∧ d = Nat.card (S ⧸ R ⟨0, by omega⟩) ∧ IsPreprimitive H (Fin d) ∧
      (∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) ∧
      (∀ g : G, g ∈ M ↔ (eG g).1.right = 1 ∧ ∀ i : Fin m, (eG g).1.left i ∈ φ₀.range) ∧
      φ₀.range.Normal ∧
      (∀ s : S, s ∈ φ₀.ker ↔ ∀ t : S, t⁻¹ * s * t ∈ R ⟨0, by omega⟩) ∧
      (∀ s : S, φ₀ s ∈ stabilizer H (eΩ ω₀ ⟨0, by omega⟩) ↔ s ∈ R ⟨0, by omega⟩) ∧
      (∀ h : H, ∃ g : G, π g ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
        ∀ s : S, h * φ₀ s * h⁻¹ = φ₀ (α g ⟨0, by omega⟩ s)) ∧
      (∀ g : G, π g ⟨0, by omega⟩ = ⟨0, by omega⟩ →
        ∃ h : H, ∀ s : S, h * φ₀ s * h⁻¹ = φ₀ (α g ⟨0, by omega⟩ s)) := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  have hSfin : Finite S := Finite.of_injective
    (fun s : S ↦ e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s))
    fun s₁ s₂ h ↦ by
      have := congrFun (congrArg e h) i₀
      simpa using this
  have hπ_stab_tr : ∀ i j : Fin m, ∃ p ∈ stabilizer G ω₀, π p i = j := fun i j ↦ by
    obtain ⟨⟨σ, g, hg⟩, hσ⟩ := @exists_smul_eq _ _ _ hπ_tr i j
    have hgij : π g i = j := by simpa [← hg] using hσ
    obtain ⟨b, hb⟩ := @exists_smul_eq _ _ _ hMtr (g • ω₀) ω₀
    change b.1 • (g • ω₀) = ω₀ at hb
    refine ⟨b.1 * g, by simpa [mem_stabilizer_iff, mul_smul] using hb, ?_⟩
    rw [map_mul, hπ_M b, one_mul, hgij]
  have hα_R : ∀ p ∈ stabilizer G ω₀, ∀ (i : Fin m) (s : S), s ∈ R i ↔ α p i s ∈ R (π p i) := by
    intro p hp i s
    let b : M := e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i s)
    have hb_iff : b.1 ∈ stabilizer G ω₀ ↔ s ∈ R i := by
      rw [hstab b]
      constructor
      · intro h; simpa [b] using h i
      · intro hs j
        by_cases hji : j = i
        · subst hji; simpa [b] using hs
        · simp [b, hji, one_mem]
    have hconj_mem : p * b.1 * p⁻¹ ∈ stabilizer G ω₀ ↔ b.1 ∈ stabilizer G ω₀ := by
      rw [mem_stabilizer_iff, mem_stabilizer_iff]
      have hp' : p • ω₀ = ω₀ := hp
      have hp_inv : p⁻¹ • ω₀ = ω₀ := by rw [inv_smul_eq_iff, hp']
      constructor
      · intro h
        rw [mul_smul, mul_smul, hp_inv] at h
        exact smul_left_cancel p (h.trans hp'.symm)
      · intro h
        rw [mul_smul, mul_smul, hp_inv, h, hp']
    let c : M := ⟨p * b.1 * p⁻¹, hMnorm.conj_mem b.1 b.2 p⟩
    have hc_iff : c.1 ∈ stabilizer G ω₀ ↔ α p i s ∈ R (π p i) := by
      rw [hstab c]
      constructor
      · intro h
        have hi := h (π p i)
        rw [hconj p b i] at hi
        simpa [b] using hi
      · intro hs j
        let j' : Fin m := (π p)⁻¹ j
        have hj : π p j' = j := Equiv.apply_symm_apply (π p) j
        rw [← hj, hconj p b j']
        by_cases hji : j' = i
        · rw [hji]; simpa [b] using hs
        · simp [b, hji, map_one, one_mem]
    exact hb_iff.symm.trans (hconj_mem.symm.trans hc_iff)
  let Q₀ := S ⧸ R i₀
  have hQ₀_nt : Nontrivial Q₀ := by
    have hex : ∃ s : S, s ∉ R i₀ := by
      by_contra h; push Not at h
      exact hR_ne_top (top_unique fun s _ ↦ h s)
    obtain ⟨s, hs⟩ := hex
    refine ⟨(s : Q₀), ((1 : S) : Q₀), fun heq ↦ hs ?_⟩
    have hmem : s⁻¹ * 1 ∈ R i₀ := QuotientGroup.eq.mp heq
    simpa using (R i₀).inv_mem hmem
  let q₀ : Ω → Q₀ := fun ω ↦
    ((e (@exists_smul_eq _ _ _ hMtr ω₀ ω).choose i₀ : S) : Q₀)
  have hq₀_smul : ∀ b : M, q₀ (b.1 • ω₀) = ((e b i₀ : S) : Q₀) := fun b ↦ by
    let b' : M := (@exists_smul_eq _ _ _ hMtr ω₀ (b.1 • ω₀)).choose
    have hb' : b'.1 • ω₀ = b.1 • ω₀ := (@exists_smul_eq _ _ _ hMtr ω₀ (b.1 • ω₀)).choose_spec
    have hmem : (b'⁻¹ * b).1 ∈ stabilizer G ω₀ := by
      rw [mem_stabilizer_iff]
      change (b'.1⁻¹ * b.1) • ω₀ = ω₀
      rw [mul_smul, ← hb', inv_smul_smul]
    have hi : e (b'⁻¹ * b) i₀ ∈ R i₀ := (hstab (b'⁻¹ * b)).mp hmem i₀
    exact QuotientGroup.eq.mpr (by simpa [map_mul, map_inv] using hi)
  have hq₀_surj : Function.Surjective q₀ := fun u ↦ by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective u
    refine ⟨(e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s)).1 • ω₀, ?_⟩
    rw [hq₀_smul, MulEquiv.apply_symm_apply]
    simp
  let K₀ : Subgroup G :=
    { carrier := {g : G | π g i₀ = i₀}
      one_mem' := by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        change π (g₁ * g₂) i₀ = i₀
        rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, h₂, h₁]
      inv_mem' := fun {g} hg ↦ by
        change π g⁻¹ i₀ = i₀
        rw [map_inv]
        exact Equiv.Perm.inv_def (π g) ▸ (Equiv.symm_apply_eq (π g)).mpr hg.symm }
  have hK₀_compat : ∀ (k : K₀) (ω₁ ω₂ : Ω), q₀ ω₁ = q₀ ω₂ → q₀ (k.1 • ω₁) = q₀ (k.1 • ω₂) := by
    intro k ω₁ ω₂ hq
    obtain ⟨b₁, rfl⟩ := @exists_smul_eq _ _ _ hMtr ω₀ ω₁
    obtain ⟨b₂, rfl⟩ := @exists_smul_eq _ _ _ hMtr ω₀ ω₂
    obtain ⟨c, hc⟩ := @exists_smul_eq _ _ _ hMtr ω₀ (k.1 • ω₀)
    change c.1 • ω₀ = k.1 • ω₀ at hc
    let p : G := c.1⁻¹ * k.1
    have hp_stab : p ∈ stabilizer G ω₀ := by
      rw [mem_stabilizer_iff]
      change (c.1⁻¹ * k.1) • ω₀ = ω₀
      rw [mul_smul, ← hc, inv_smul_smul]
    have hp_K₀ : π p i₀ = i₀ := by
      change π (c.1⁻¹ * k.1) i₀ = i₀
      rw [map_mul, map_inv, hπ_M c, inv_one, one_mul]
      exact k.2
    have hq_rel : (e b₁ i₀)⁻¹ * e b₂ i₀ ∈ R i₀ := by
      rw [hq₀_smul, hq₀_smul] at hq
      exact QuotientGroup.eq.mp hq
    have hcalc : ∀ b : M, q₀ (k.1 • (b.1 • ω₀)) =
        ((e c i₀ * α p i₀ (e b i₀) : S) : Q₀) := fun b ↦ by
      have hk : k.1 = c.1 * p := by simp [p]
      have heq : k.1 • (b.1 • ω₀) = (c * ⟨p * b.1 * p⁻¹, hMnorm.conj_mem b.1 b.2 p⟩).1 • ω₀ := by
        have hp0 : p • ω₀ = ω₀ := hp_stab
        change k.1 • (b.1 • ω₀) = (c.1 * (p * b.1 * p⁻¹)) • ω₀
        calc k.1 • (b.1 • ω₀) = (c.1 * p) • (b.1 • ω₀) := by rw [hk]
          _ = (c.1 * (p * b.1 * p⁻¹)) • (p • ω₀) := by simp [mul_smul, mul_assoc]
          _ = (c.1 * (p * b.1 * p⁻¹)) • ω₀ := by rw [hp0]
      rw [heq, hq₀_smul, map_mul, Pi.mul_apply]
      have hconj_p := hconj p b i₀
      rw [hp_K₀] at hconj_p
      rw [hconj_p]
    rw [hcalc b₁, hcalc b₂]
    refine QuotientGroup.eq.mpr ?_
    have hstep : (e c i₀ * α p i₀ (e b₁ i₀))⁻¹ * (e c i₀ * α p i₀ (e b₂ i₀)) =
        α p i₀ ((e b₁ i₀)⁻¹ * e b₂ i₀) := by
      simp [mul_assoc, map_mul, map_inv]
    rw [hstep]
    have hpres := (hα_R p hp_stab i₀ ((e b₁ i₀)⁻¹ * e b₂ i₀)).mp hq_rel
    rwa [hp_K₀] at hpres
  let actQ₀ (k : K₀) (u : Q₀) : Q₀ := q₀ (k.1 • (hq₀_surj u).choose)
  have hactQ₀_spec : ∀ (k : K₀) (ω : Ω), actQ₀ k (q₀ ω) = q₀ (k.1 • ω) := fun k ω ↦
    hK₀_compat k _ ω (hq₀_surj (q₀ ω)).choose_spec
  let φK' : K₀ →* Equiv.Perm Q₀ :=
    { toFun := fun k ↦
        { toFun := actQ₀ k
          invFun := actQ₀ k⁻¹
          left_inv := fun u ↦ by
            obtain ⟨ω, rfl⟩ := hq₀_surj u
            rw [hactQ₀_spec k ω, hactQ₀_spec k⁻¹ (k.1 • ω), ← mul_smul, Subgroup.coe_inv,
              inv_mul_cancel, one_smul]
          right_inv := fun u ↦ by
            obtain ⟨ω, rfl⟩ := hq₀_surj u
            rw [hactQ₀_spec k⁻¹ ω, hactQ₀_spec k (k⁻¹.1 • ω), ← mul_smul, Subgroup.coe_inv,
              mul_inv_cancel, one_smul] }
      map_one' := Equiv.ext fun u ↦ by
        obtain ⟨ω, rfl⟩ := hq₀_surj u
        change actQ₀ 1 (q₀ ω) = q₀ ω
        rw [hactQ₀_spec]; simp
      map_mul' := fun k₁ k₂ ↦ Equiv.ext fun u ↦ by
        obtain ⟨ω, rfl⟩ := hq₀_surj u
        change actQ₀ (k₁ * k₂) (q₀ ω) = actQ₀ k₁ (actQ₀ k₂ (q₀ ω))
        rw [hactQ₀_spec (k₁ * k₂) ω, hactQ₀_spec k₂ ω, hactQ₀_spec k₁ (k₂.1 • ω)]
        simp [mul_smul] }
  let d : ℕ := Nat.card Q₀
  have hd : 2 ≤ d := Finite.one_lt_card
  let eΔ : Q₀ ≃ Fin d := Finite.equivFin Q₀
  let q : Ω → Fin d := fun ω ↦ eΔ (q₀ ω)
  let φK : K₀ →* Equiv.Perm (Fin d) :=
    { toFun := fun k ↦ eΔ.permCongr (φK' k)
      map_one' := Equiv.ext fun x ↦ by simp [map_one]
      map_mul' := fun k₁ k₂ ↦ Equiv.ext fun x ↦ by simp [map_mul] }
  have hφK_spec : ∀ (k : K₀) (ω : Ω), φK k (q ω) = q (k.1 • ω) := fun k ω ↦ by
    change eΔ (φK' k (eΔ.symm (eΔ (q₀ ω)))) = eΔ (q₀ (k.1 • ω))
    rw [Equiv.symm_apply_apply]
    exact congrArg eΔ (hactQ₀_spec k ω)
  let H : Subgroup (Equiv.Perm (Fin d)) := φK.range
  let t : Fin m → G := fun i ↦ if i = i₀ then 1 else (hπ_stab_tr i₀ i).choose
  have ht_stab : ∀ i : Fin m, t i ∈ stabilizer G ω₀ := fun i ↦ by
    by_cases hi : i = i₀
    · simp [t, hi, one_mem]
    · simp only [t, hi, ite_false]; exact (hπ_stab_tr i₀ i).choose_spec.1
  have ht_π : ∀ i : Fin m, π (t i) i₀ = i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [t]
    · simp only [t, hi, ite_false]; exact (hπ_stab_tr i₀ i).choose_spec.2
  have ht_i₀ : t i₀ = 1 := by simp [t]
  have hπ_t_inv : ∀ i : Fin m, π (t i)⁻¹ i = i₀ := fun i ↦ by
    rw [map_inv]
    exact (Equiv.Perm.inv_def (π (t i))) ▸ (Equiv.symm_apply_eq (π (t i))).mpr (ht_π i).symm
  let eΩ_fun : Ω → (Fin m → Fin d) := fun ω i ↦ q ((t i)⁻¹ • ω)
  have heΩ_bij : Function.Bijective eΩ_fun := by
    constructor
    · intro ω₁ ω₂ hEq
      obtain ⟨b₁, rfl⟩ := @exists_smul_eq _ _ _ hMtr ω₀ ω₁
      obtain ⟨b₂, rfl⟩ := @exists_smul_eq _ _ _ hMtr ω₀ ω₂
      suffices hmem : (b₂⁻¹ * b₁).1 ∈ stabilizer G ω₀ by
        have hfix : (b₂.1⁻¹ * b₁.1) • ω₀ = ω₀ := hmem
        rw [mul_smul, inv_smul_eq_iff] at hfix
        exact hfix
      refine (hstab (b₂⁻¹ * b₁)).mpr fun i ↦ ?_
      have hi : q ((t i)⁻¹ • (b₁.1 • ω₀)) = q ((t i)⁻¹ • (b₂.1 • ω₀)) := congrFun hEq i
      have hi' : q₀ ((t i)⁻¹ • (b₁.1 • ω₀)) = q₀ ((t i)⁻¹ • (b₂.1 • ω₀)) := eΔ.injective hi
      have hti_fix : t i • ω₀ = ω₀ := ht_stab i
      have hstep : ∀ b : M, (t i)⁻¹ • (b.1 • ω₀) =
          (⟨(t i)⁻¹ * b.1 * ((t i)⁻¹)⁻¹, hMnorm.conj_mem b.1 b.2 (t i)⁻¹⟩ : M).1 • ω₀ := fun b ↦ by
        simp only [inv_inv, mul_smul, hti_fix]
      rw [hstep b₁, hstep b₂, hq₀_smul, hq₀_smul] at hi'
      have hrel := QuotientGroup.eq.mp hi'
      have hconj₁ : e ⟨(t i)⁻¹ * b₁.1 * ((t i)⁻¹)⁻¹, hMnorm.conj_mem b₁.1 b₁.2 (t i)⁻¹⟩ i₀ =
          α (t i)⁻¹ i (e b₁ i) := by
        simpa only [hπ_t_inv i] using hconj (t i)⁻¹ b₁ i
      have hconj₂ : e ⟨(t i)⁻¹ * b₂.1 * ((t i)⁻¹)⁻¹, hMnorm.conj_mem b₂.1 b₂.2 (t i)⁻¹⟩ i₀ =
          α (t i)⁻¹ i (e b₂ i) := by
        simpa only [hπ_t_inv i] using hconj (t i)⁻¹ b₂ i
      rw [hconj₁, hconj₂] at hrel
      have hinv : α (t i)⁻¹ i (e (b₂⁻¹ * b₁) i) ∈ R i₀ := by
        simpa [map_mul, map_inv] using (R i₀).inv_mem hrel
      have hpres := (hα_R (t i)⁻¹ ((stabilizer G ω₀).inv_mem (ht_stab i)) i (e (b₂⁻¹ * b₁) i)).mpr
      rw [hπ_t_inv i] at hpres
      exact hpres hinv
    · intro v
      let u : Fin m → S := fun i ↦ (QuotientGroup.mk_surjective (eΔ.symm (v i))).choose
      have hu : ∀ i : Fin m, ((u i : S) : Q₀) = eΔ.symm (v i) := fun i ↦
        (QuotientGroup.mk_surjective (eΔ.symm (v i))).choose_spec
      let b : M := e.symm (fun i ↦ (α (t i)⁻¹ i).symm (u i))
      refine ⟨b.1 • ω₀, funext fun i ↦ ?_⟩
      have hti_fix : t i • ω₀ = ω₀ := ht_stab i
      have hstep : (t i)⁻¹ • (b.1 • ω₀) =
          (⟨(t i)⁻¹ * b.1 * ((t i)⁻¹)⁻¹, hMnorm.conj_mem b.1 b.2 (t i)⁻¹⟩ : M).1 • ω₀ := by
        simp only [inv_inv, mul_smul, hti_fix]
      change eΔ (q₀ ((t i)⁻¹ • (b.1 • ω₀))) = v i
      rw [hstep, hq₀_smul]
      have hconj_b : e ⟨(t i)⁻¹ * b.1 * ((t i)⁻¹)⁻¹, hMnorm.conj_mem b.1 b.2 (t i)⁻¹⟩ i₀ =
          α (t i)⁻¹ i (e b i) := by
        simpa only [hπ_t_inv i] using hconj (t i)⁻¹ b i
      rw [hconj_b]
      simp only [b, MulEquiv.apply_symm_apply, hu, Equiv.apply_symm_apply]
  let eΩ : Ω ≃ (Fin m → Fin d) := Equiv.ofBijective eΩ_fun heΩ_bij
  have hk_mem : ∀ (g : G) (i : Fin m), (t i)⁻¹ * g * t ((π g)⁻¹ i) ∈ K₀ := fun g i ↦ by
    change π ((t i)⁻¹ * g * t ((π g)⁻¹ i)) i₀ = i₀
    rw [map_mul, map_mul, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      Function.comp_apply, ht_π, Equiv.Perm.inv_def, Equiv.apply_symm_apply, hπ_t_inv]
  let Ψ : G →* TauCeti.WreathProduct H (Fin m) :=
    { toFun := fun g ↦
        ⟨fun i ↦ ⟨φK ⟨(t i)⁻¹ * g * t ((π g)⁻¹ i), hk_mem g i⟩, ⟨_, rfl⟩⟩, π g⟩
      map_one' := SemidirectProduct.ext (funext fun i ↦ Subtype.ext <| by
        have h1 : (⟨(t i)⁻¹ * 1 * t ((π 1)⁻¹ i), hk_mem 1 i⟩ : K₀) = 1 :=
          Subtype.ext (by simp)
        change φK ⟨(t i)⁻¹ * 1 * t ((π 1)⁻¹ i), hk_mem 1 i⟩ = 1
        rw [h1, map_one]) (map_one π)
      map_mul' := fun g₁ g₂ ↦ SemidirectProduct.ext (funext fun i ↦ Subtype.ext <| by
        change φK ⟨(t i)⁻¹ * (g₁ * g₂) * t ((π (g₁ * g₂))⁻¹ i), hk_mem (g₁ * g₂) i⟩ =
          φK ⟨(t i)⁻¹ * g₁ * t ((π g₁)⁻¹ i), hk_mem g₁ i⟩ *
            φK ⟨(t ((π g₁)⁻¹ i))⁻¹ * g₂ * t ((π g₂)⁻¹ ((π g₁)⁻¹ i)),
              hk_mem g₂ ((π g₁)⁻¹ i)⟩
        rw [← map_mul]
        congr 1
        refine Subtype.ext ?_
        simp only [Subgroup.coe_mul, map_mul, mul_inv_rev, Equiv.Perm.coe_mul,
          Function.comp_apply, mul_assoc, mul_inv_cancel_left]) (map_mul π g₁ g₂) }
  have hΨ_smul : ∀ (g : G) (ω : Ω), eΩ (g • ω) = Ψ g • eΩ ω := fun g ω ↦ funext fun i ↦ by
    change q ((t i)⁻¹ • (g • ω)) =
      φK ⟨(t i)⁻¹ * g * t ((π g)⁻¹ i), hk_mem g i⟩ (q ((t ((π g)⁻¹ i))⁻¹ • ω))
    rw [hφK_spec]
    congr 1
    simp [mul_smul, mul_assoc]
  have hΨ_inj : Function.Injective Ψ := fun g₁ g₂ hEq ↦
    eq_of_smul_eq_smul fun ω ↦ eΩ.injective (by rw [hΨ_smul, hΨ_smul, hEq])
  let G' : Subgroup (TauCeti.WreathProduct H (Fin m)) := Ψ.range
  let eG : G ≃* G' := MulEquiv.ofBijective Ψ.rangeRestrict
    ⟨fun _ _ h ↦ hΨ_inj (congrArg Subtype.val h), fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  have hφK_of_M : ∀ b : M, φK ⟨b.1, by change π b.1 i₀ = i₀; rw [hπ_M b]; rfl⟩ =
      φK ⟨(e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ (e b i₀))).1, by
        change π _ i₀ = i₀; rw [hπ_M]; rfl⟩ := fun b ↦ by
    refine Equiv.ext fun x ↦ ?_
    obtain ⟨ω, rfl⟩ : ∃ ω : Ω, q ω = x := by
      obtain ⟨ω, hω⟩ := hq₀_surj (eΔ.symm x)
      exact ⟨ω, by simp [q, hω]⟩
    obtain ⟨c, rfl⟩ := @exists_smul_eq _ _ _ hMtr ω₀ ω
    rw [hφK_spec, hφK_spec]
    change eΔ (q₀ (b.1 • (c.1 • ω₀))) =
      eΔ (q₀ ((e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ (e b i₀))).1 • (c.1 • ω₀)))
    rw [← mul_smul, ← mul_smul]
    change eΔ (q₀ ((b * c).1 • ω₀)) =
      eΔ (q₀ (((e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ (e b i₀))) * c).1 • ω₀))
    rw [hq₀_smul, hq₀_smul, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply,
      MulEquiv.apply_symm_apply]
    simp
  let φ₀ : S →* H :=
    { toFun := fun s ↦ ⟨φK ⟨(e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s)).1, by
        change π _ i₀ = i₀; rw [hπ_M]; rfl⟩, ⟨_, rfl⟩⟩
      map_one' := Subtype.ext (by
        have h1 : (⟨(e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ 1)).1, by
          change π _ i₀ = i₀; rw [hπ_M]; rfl⟩ : K₀) = 1 := Subtype.ext (by simp)
        change φK ⟨(e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ 1)).1, _⟩ = 1
        rw [h1, map_one])
      map_mul' := fun s₁ s₂ ↦ Subtype.ext (by
        change φK ⟨(e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ (s₁ * s₂))).1, _⟩ =
          φK ⟨(e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s₁)).1, _⟩ *
            φK ⟨(e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s₂)).1, _⟩
        rw [← map_mul]
        congr 1
        refine Subtype.ext ?_
        simp [map_mul]) }
  have hφ₀_apply : ∀ (s : S) (b : M), φ₀ s • q (b.1 • ω₀) = eΔ ((s * e b i₀ : S) : Q₀) :=
    fun s b ↦ by
      change φK ⟨(e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s)).1, _⟩ (q (b.1 • ω₀)) = _
      rw [hφK_spec]
      change eΔ (q₀ ((e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s)).1 • (b.1 • ω₀))) = _
      rw [← mul_smul]
      change eΔ (q₀ (((e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s)) * b).1 • ω₀)) = _
      rw [hq₀_smul, map_mul, Pi.mul_apply, MulEquiv.apply_symm_apply]
      simp
  have hφ₀_qω₀ : ∀ s : S, φ₀ s • q ω₀ = eΔ ((s : S) : Q₀) := fun s ↦ by
    have h := hφ₀_apply s 1
    simpa only [OneMemClass.coe_one, one_smul, map_one, Pi.one_apply, mul_one] using h
  have hH_tr : IsPretransitive H (Fin d) := ⟨fun x y ↦ by
    obtain ⟨s₁, hs₁⟩ := QuotientGroup.mk_surjective (eΔ.symm x)
    obtain ⟨s₂, hs₂⟩ := QuotientGroup.mk_surjective (eΔ.symm y)
    refine ⟨φ₀ (s₂ * s₁⁻¹), ?_⟩
    have hx : q ((e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s₁)).1 • ω₀) = x := by
      change eΔ (q₀ _) = x
      rw [hq₀_smul, MulEquiv.apply_symm_apply]
      simp [hs₁]
    rw [← hx, hφ₀_apply]
    simp [hs₂]⟩
  have heΩ_ω₀ : ∀ i : Fin m, eΩ ω₀ i = q ω₀ := fun i ↦ by
    change q ((t i)⁻¹ • ω₀) = q ω₀
    have hti : (t i)⁻¹ • ω₀ = ω₀ := (stabilizer G ω₀).inv_mem (ht_stab i)
    rw [hti]
  have hH_prim : IsPreprimitive H (Fin d) := by
    have : Nontrivial (Fin d) :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
    rw [isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer H (q ω₀)]
    refine ⟨hH_tr, fun htop ↦ ?_, fun U hlt ↦ ?_⟩
    · obtain ⟨x, hx⟩ := exists_ne (q ω₀)
      obtain ⟨h, hh⟩ := @exists_smul_eq _ _ _ hH_tr (q ω₀) x
      have hmem : h ∈ stabilizer H (q ω₀) := htop.symm ▸ Subgroup.mem_top h
      exact hx (hh.symm.trans hmem)
    · let K : Subgroup G :=
        { carrier := {g : G | ∀ i : Fin m, (Ψ g).left i ∈ U}
          one_mem' := fun i ↦ by rw [map_one]; exact U.one_mem
          mul_mem' := fun {g₁ g₂} h₁ h₂ i ↦ by
            rw [map_mul, TauCeti.PermutationWreathProduct.mul_left]
            exact U.mul_mem (h₁ i) (h₂ _)
          inv_mem' := fun {g} hg i ↦ by
            have h1 : (Ψ (g⁻¹ * g)).left i = 1 := by simp
            rw [map_mul, TauCeti.PermutationWreathProduct.mul_left] at h1
            have hinv : (Ψ g⁻¹).left i = ((Ψ g).left ((π g⁻¹)⁻¹ i))⁻¹ :=
              eq_inv_of_mul_eq_one_left h1
            rw [hinv]
            exact U.inv_mem (hg _) }
      have hG₀_le : stabilizer G ω₀ ≤ K := fun p hp i ↦ hlt.le <| by
        rw [mem_stabilizer_iff]
        have hfix : (Ψ p • eΩ ω₀) i = eΩ ω₀ i := by
          rw [← hΨ_smul p ω₀, show p • ω₀ = ω₀ from hp]
        simpa [heΩ_ω₀] using hfix
      have hG₀_lt : stabilizer G ω₀ < K := by
        refine lt_of_le_of_ne hG₀_le fun hEq ↦ ?_
        obtain ⟨u, huU, huNot⟩ := IsConcreteLE.exists_of_lt hlt
        obtain ⟨k, hk⟩ := u.2
        obtain ⟨c, hc⟩ := @exists_smul_eq _ _ _ hMtr ω₀ (k.1 • ω₀)
        change c.1 • ω₀ = k.1 • ω₀ at hc
        let p : G := c.1⁻¹ * k.1
        have hp_stab : p ∈ stabilizer G ω₀ := by
          rw [mem_stabilizer_iff]; change (c.1⁻¹ * k.1) • ω₀ = ω₀
          rw [mul_smul, ← hc, inv_smul_smul]
        have hp_K₀ : p ∈ K₀ := by
          change π (c.1⁻¹ * k.1) i₀ = i₀
          rw [map_mul, map_inv, hπ_M c, inv_one, one_mul]; exact k.2
        have hp_U : (⟨φK ⟨p, hp_K₀⟩, ⟨_, rfl⟩⟩ : H) ∈ U := hlt.le <| by
          rw [mem_stabilizer_iff]
          change φK ⟨p, hp_K₀⟩ (q ω₀) = q ω₀
          rw [hφK_spec]; exact congrArg q hp_stab
        have hc_K₀ : c.1 ∈ K₀ := by change π c.1 i₀ = i₀; rw [hπ_M c]; rfl
        have hck : (⟨φK ⟨c.1, hc_K₀⟩, ⟨_, rfl⟩⟩ : H) = u * (⟨φK ⟨p, hp_K₀⟩, ⟨_, rfl⟩⟩ : H)⁻¹ := by
          refine Subtype.ext ?_
          change φK ⟨c.1, hc_K₀⟩ = u.1 * (φK ⟨p, hp_K₀⟩)⁻¹
          rw [← hk, ← map_inv, ← map_mul]
          congr 1; exact Subtype.ext (by simp [p])
        have hc_U : (⟨φK ⟨c.1, hc_K₀⟩, ⟨_, rfl⟩⟩ : H) ∈ U := hck ▸ U.mul_mem huU (U.inv_mem hp_U)
        have hc_not : (⟨φK ⟨c.1, hc_K₀⟩, ⟨_, rfl⟩⟩ : H) ∉ stabilizer H (q ω₀) := fun hfix ↦ by
          have hu_fix : u ∈ stabilizer H (q ω₀) := by
            have h1 : u = ⟨φK ⟨c.1, hc_K₀⟩, ⟨_, rfl⟩⟩ * ⟨φK ⟨p, hp_K₀⟩, ⟨_, rfl⟩⟩ := by
              rw [hck, inv_mul_cancel_right]
            rw [h1]
            refine (stabilizer H (q ω₀)).mul_mem hfix ?_
            rw [mem_stabilizer_iff]
            change φK ⟨p, hp_K₀⟩ (q ω₀) = q ω₀
            rw [hφK_spec]; exact congrArg q hp_stab
          exact huNot hu_fix
        let c₀ : M := e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ (e c i₀))
        have hc₀_K : c₀.1 ∈ K := fun j ↦ by
          have hπc₀ : π c₀.1 = 1 := hπ_M c₀
          let cj : M := ⟨(t j)⁻¹ * c₀.1 * ((t j)⁻¹)⁻¹, hMnorm.conj_mem c₀.1 c₀.2 (t j)⁻¹⟩
          have hkj : (⟨(t j)⁻¹ * c₀.1 * t ((π c₀.1)⁻¹ j), hk_mem c₀.1 j⟩ : K₀) =
              ⟨cj.1, by change π cj.1 i₀ = i₀; rw [hπ_M cj]; rfl⟩ :=
            Subtype.ext (by simp [cj, hπc₀])
          have hleft : (Ψ c₀.1).left j = φ₀ (e cj i₀) := Subtype.ext <| by
            change φK ⟨(t j)⁻¹ * c₀.1 * t ((π c₀.1)⁻¹ j), hk_mem c₀.1 j⟩ = _
            rw [hkj, hφK_of_M cj]; rfl
          rw [hleft]
          by_cases hji : j = i₀
          · subst hji
            have hecj : e cj i₀ = e c i₀ := by
              have hcj_eq : cj = c₀ := Subtype.ext (by simp [cj, ht_i₀])
              rw [hcj_eq]; simp [c₀]
            have hφ_eq : φ₀ (e cj i₀) = ⟨φK ⟨c.1, hc_K₀⟩, ⟨_, rfl⟩⟩ := Subtype.ext <| by
              change φK _ = φK ⟨c.1, hc_K₀⟩
              rw [hecj, hφK_of_M c]
            rw [hφ_eq]; exact hc_U
          · have hecj : e cj i₀ = 1 := by
              have h1 := hconj (t j)⁻¹ c₀ j
              rw [hπ_t_inv j] at h1
              simpa [cj, c₀, hji, map_one] using h1
            rw [hecj, map_one]; exact U.one_mem
        have hc₀_not_stab : c₀.1 ∉ stabilizer G ω₀ := fun hfix ↦ by
          have hleft_i₀ : (Ψ c₀.1).left i₀ = ⟨φK ⟨c.1, hc_K₀⟩, ⟨_, rfl⟩⟩ := Subtype.ext <| by
            change φK ⟨(t i₀)⁻¹ * c₀.1 * t ((π c₀.1)⁻¹ i₀), hk_mem c₀.1 i₀⟩ = φK ⟨c.1, hc_K₀⟩
            have h1 : (⟨(t i₀)⁻¹ * c₀.1 * t ((π c₀.1)⁻¹ i₀), hk_mem c₀.1 i₀⟩ : K₀) =
                ⟨c₀.1, by change π c₀.1 i₀ = i₀; rw [hπ_M c₀]; rfl⟩ :=
              Subtype.ext (by simp [ht_i₀, hπ_M c₀])
            rw [h1, hφK_of_M c]
          apply hc_not
          rw [← hleft_i₀, mem_stabilizer_iff]
          have h2 : (Ψ c₀.1 • eΩ ω₀) i₀ = eΩ ω₀ i₀ := by
            rw [← hΨ_smul c₀.1 ω₀, show c₀.1 • ω₀ = ω₀ from hfix]
          simpa [heΩ_ω₀] using h2
        exact hc₀_not_stab (hEq ▸ hc₀_K)
      have hK_top : K = ⊤ :=
        (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G ω₀).2 K hG₀_lt
      refine top_unique fun h _ ↦ ?_
      obtain ⟨k, hk⟩ := h.2
      have hk_in : k.1 ∈ K := hK_top.symm ▸ Subgroup.mem_top k.1
      have hleft_i₀ : (Ψ k.1).left i₀ = h := Subtype.ext <| by
        change φK ⟨(t i₀)⁻¹ * k.1 * t ((π k.1)⁻¹ i₀), hk_mem k.1 i₀⟩ = h.1
        have hinv : (π k.1)⁻¹ i₀ = i₀ :=
          (Equiv.Perm.inv_def (π k.1)) ▸ (Equiv.symm_apply_eq (π k.1)).mpr k.2.symm
        have h1 : (⟨(t i₀)⁻¹ * k.1 * t ((π k.1)⁻¹ i₀), hk_mem k.1 i₀⟩ : K₀) = k :=
          Subtype.ext (by simp [ht_i₀, hinv])
        rw [h1, hk]
      exact hleft_i₀ ▸ hk_in i₀
  have hconj_K₀ : ∀ (k : K₀) (s : S),
      (⟨φK k, ⟨k, rfl⟩⟩ : H) * φ₀ s * (⟨φK k, ⟨k, rfl⟩⟩ : H)⁻¹ = φ₀ (α k.1 i₀ s) := by
    intro k s
    refine Subtype.ext ?_
    let b : M := e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ s)
    let c : M := ⟨k.1 * b.1 * k.1⁻¹, hMnorm.conj_mem b.1 b.2 k.1⟩
    have hc_eq : c = e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ (α k.1 i₀ s)) := by
      apply e.injective
      funext j
      let j' : Fin m := (π k.1)⁻¹ j
      have hj : π k.1 j' = j := Equiv.apply_symm_apply (π k.1) j
      rw [← hj, hconj k.1 b j']
      by_cases hji : j' = i₀
      · rw [hji]
        have hk0 : π k.1 i₀ = i₀ := k.2
        simp [b, hk0]
      · have hk_ne : π k.1 j' ≠ i₀ := fun heq ↦ hji ((π k.1).injective (heq.trans k.2.symm))
        simp [b, hji, hk_ne, map_one]
    change φK k * φK ⟨b.1, _⟩ * (φK k)⁻¹ =
      φK ⟨(e.symm (MonoidHom.mulSingle _ i₀ (α k.1 i₀ s))).1, _⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    refine Subtype.ext ?_
    change k.1 * b.1 * k.1⁻¹ = _
    exact congrArg Subtype.val hc_eq
  have hφ₀_norm : φ₀.range.Normal := ⟨by
    rintro _ ⟨s, rfl⟩ h
    obtain ⟨k, hk⟩ := h.2
    have hh : h = ⟨φK k, ⟨k, rfl⟩⟩ := Subtype.ext hk.symm
    rw [hh, hconj_K₀ k s]
    exact ⟨α k.1 i₀ s, rfl⟩⟩
  have hbase_iff : ∀ g : G, g ∈ M ↔
      (eG g).1.right = 1 ∧ ∀ i : Fin m, (eG g).1.left i ∈ φ₀.range := by
    intro g
    constructor
    · intro hg
      have hπg : π g = 1 := hπ_M ⟨g, hg⟩
      refine ⟨hπg, fun i ↦ ?_⟩
      let bi : M := ⟨(t i)⁻¹ * g * ((t i)⁻¹)⁻¹, hMnorm.conj_mem g hg (t i)⁻¹⟩
      refine ⟨e bi i₀, Subtype.ext ?_⟩
      change φK ⟨(e.symm (MonoidHom.mulSingle _ i₀ (e bi i₀))).1, _⟩ =
        φK ⟨(t i)⁻¹ * g * t ((π g)⁻¹ i), hk_mem g i⟩
      rw [← hφK_of_M bi]
      congr 1
      exact Subtype.ext (by simp [bi, hπg])
    · rintro ⟨hright, hleft⟩
      have hπg : π g = 1 := hright
      let s : Fin m → S := fun i ↦ (hleft i).choose
      have hs : ∀ i : Fin m, φ₀ (s i) = (Ψ g).left i := fun i ↦ (hleft i).choose_spec
      let b : M := e.symm (fun i ↦ (α (t i)⁻¹ i).symm (s i))
      have hΨ_eq : Ψ b.1 = Ψ g := SemidirectProduct.ext (funext fun i ↦ by
        rw [← hs i]
        refine Subtype.ext ?_
        let bi : M := ⟨(t i)⁻¹ * b.1 * ((t i)⁻¹)⁻¹, hMnorm.conj_mem b.1 b.2 (t i)⁻¹⟩
        have hbi : e bi i₀ = s i := by
          have h1 := hconj (t i)⁻¹ b i
          rw [hπ_t_inv i] at h1
          simpa [bi, b] using h1
        change φK ⟨(t i)⁻¹ * b.1 * t ((π b.1)⁻¹ i), hk_mem b.1 i⟩ =
          φK ⟨(e.symm (MonoidHom.mulSingle _ i₀ (s i))).1, _⟩
        have h1 : (⟨(t i)⁻¹ * b.1 * t ((π b.1)⁻¹ i), hk_mem b.1 i⟩ : K₀) =
            ⟨bi.1, by change π bi.1 i₀ = i₀; rw [hπ_M bi]; rfl⟩ :=
          Subtype.ext (by simp [bi, hπ_M b])
        rw [h1, hφK_of_M bi, hbi]) ((hπ_M b).trans hπg.symm)
      exact (hΨ_inj hΨ_eq) ▸ b.2
  have hker_iff : ∀ s : S, s ∈ φ₀.ker ↔ ∀ u : S, u⁻¹ * s * u ∈ R i₀ := fun s ↦ by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h1 u
      let b : M := e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ u)
      have hsmul : φ₀ s • q (b.1 • ω₀) = q (b.1 • ω₀) := by rw [h1, one_smul]
      rw [hφ₀_apply s b] at hsmul
      have hq' : ((s * u : S) : Q₀) = ((u : S) : Q₀) := by
        apply eΔ.injective
        simpa [q, hq₀_smul, b] using hsmul
      have hrel := QuotientGroup.eq.mp hq'
      have hinv := (R i₀).inv_mem hrel
      simpa [mul_assoc] using hinv
    · intro hall
      refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (eΔ.symm x)
      let b : M := e.symm (MonoidHom.mulSingle (fun _ : Fin m ↦ S) i₀ u)
      have hxb : q (b.1 • ω₀) = x := by
        change eΔ (q₀ _) = x
        rw [hq₀_smul, MulEquiv.apply_symm_apply]; simp [hu]
      rw [← hxb]
      change φ₀ s • q (b.1 • ω₀) = q (b.1 • ω₀)
      rw [hφ₀_apply s b]
      change eΔ ((s * e b i₀ : S) : Q₀) = eΔ (q₀ (b.1 • ω₀))
      rw [hq₀_smul]
      congr 1
      refine QuotientGroup.eq.mpr ?_
      have hb : e b i₀ = u := by simp [b]
      rw [hb]
      simpa [mul_assoc] using (R i₀).inv_mem (hall u)
  have hstab_H : ∀ s : S, φ₀ s ∈ stabilizer H (eΩ ω₀ i₀) ↔ s ∈ R i₀ := fun s ↦ by
    rw [heΩ_ω₀ i₀, mem_stabilizer_iff, hφ₀_qω₀ s]
    have hq1 : q ω₀ = eΔ ((1 : S) : Q₀) := by
      simpa [q, one_smul] using congrArg eΔ (hq₀_smul 1)
    rw [hq1, eΔ.apply_eq_iff_eq, QuotientGroup.eq]
    simp
  exact ⟨d, H, G', eG, eΩ, φ₀, hd, rfl, hH_prim, hΨ_smul, hbase_iff, hφ₀_norm, hker_iff, hstab_H,
    fun h ↦ let ⟨k, hk⟩ := h.2; ⟨k.1, k.2, fun s ↦ by
      have hh : h = ⟨φK k, ⟨k, rfl⟩⟩ := Subtype.ext hk.symm
      rw [hh]; exact hconj_K₀ k s⟩,
    fun g hg ↦ ⟨⟨φK ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩, hconj_K₀ ⟨g, hg⟩⟩⟩

end PrimitiveWreathEmbedding

end MulAction

