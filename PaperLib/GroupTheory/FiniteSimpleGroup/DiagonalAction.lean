module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveWreath

/-!
# Diagonal Actions, Affine and Twisted Wreath Realizations, and Type Separation

This module develops the remaining (under standard Lean axioms) structural case builders and
type-uniqueness
invariants for the Liebeck–Praeger–Saxl O'Nan–Scott classification on top of `ScottLemma` and
`PrimitiveWreath`:

1. **Simple-diagonal coordinate primitivity**
   (`Subgroup.isPreprimitive_coordPermHom_of_fullDiagonal`):
   proves that a primitive action with full-diagonal socle stabilizer induces a primitive action
   on the simple direct factors of $\mathrm{Soc}(G)$.
2. **Equivariant block partitions (`MulAction.exists_blockEquiv_of_invariant_setoid`)**:
   decomposes a proper nontrivial $G$-invariant equivalence relation on `Fin k` into
   `Fin m × Fin ℓ` ($m, \ell \ge 2$) for compound diagonal actions.
3. **Outer-automorphism, affine, and twisted wreath realizations**:
   `MulAction.exists_inj_outAut_of_two_minimalNormal`,
   `MulAction.exists_agl_semidirect_of_elementaryAbelian_socle`, and
   `MulAction.exists_twistedWreath_equiv_of_regular_finPi_socle`.
4. **Type-uniqueness separation helpers**:
   minimal normality of almost-simple socles and the diagonal-stabilizer separation separating
   product action $\mathrm{PA}$ from simple and compound diagonal actions
   $\mathrm{SD}, \mathrm{CD}$.

## Main declarations

- `Subgroup.isPreprimitive_coordPermHom_of_fullDiagonal`,
  `MulAction.exists_blockEquiv_of_invariant_setoid`,
  `MulAction.exists_inj_outAut_of_two_minimalNormal`,
  `MulAction.exists_agl_semidirect_of_elementaryAbelian_socle`,
  `MulAction.exists_twistedWreath_equiv_of_regular_finPi_socle`,
  `Subgroup.isMinimalNormal_socle_of_isAlmostSimple`,
  `MulAction.eq_one_of_mem_minimalNormal_of_fullDiagonal`,
  `MulAction.eq_one_of_mem_minimalNormal_of_wreath_fullDiagonal`,
  `MulAction.exists_ne_one_mem_minimalNormal_of_wreath_nonregular`.
-/

@[expose] public section

/-! ### 3. Simple-diagonal coordinate primitivity -/

namespace Subgroup

section SimpleDiagonalPrimitivity

/-- If a finite faithful primitive action $(G, \Omega)$ has a transitive minimal normal subgroup
$M \simeq^* (\mathrm{Fin}(k) \to T)$ ($k \ge 2$, $T$ nonabelian simple) whose basepoint stabilizer
$M_{\omega_0}$ is a full diagonal subgroup, then $G$ permutes the $k$ coordinate factors of $M$
primitively. -/
theorem isPreprimitive_coordPermHom_of_fullDiagonal {G Ω T : Type*} [Group G] [MulAction G Ω]
    [Nontrivial Ω] [MulAction.IsPreprimitive G Ω] [Group T] [hT : Group.IsNonabelianSimple T]
    {M : Subgroup G} [M.Normal] (hMmin : PaperLib.Subgroup.IsMinimalNormal M) {k : ℕ}
    (hk : 2 ≤ k) (e : M ≃* (Fin k → T)) (ω₀ : Ω) (α : Fin k → MulAut T)
    (hdiag : ∀ b : M, b.1 ∈ MulAction.stabilizer G ω₀ ↔ ∃ t : T, ∀ i : Fin k, e b i = α i t) :
    MulAction.IsPreprimitive (coordPermHom e).range (Fin k) := by
  classical
  have htr := isPretransitive_coordPermHom_range e hMmin
  let i₀ : Fin k := ⟨0, by omega⟩
  have : Nontrivial (Fin k) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  rw [MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer
    (coordPermHom e).range i₀]
  refine ⟨htr, fun htop ↦ ?_, fun U hlt ↦ ?_⟩
  · obtain ⟨j, hj⟩ := exists_ne i₀
    obtain ⟨σ, hσ⟩ := @MulAction.exists_smul_eq _ _ _ htr i₀ j
    have hmem : σ ∈ MulAction.stabilizer (coordPermHom e).range i₀ := htop.symm ▸ Subgroup.mem_top σ
    exact hj (hσ.symm.trans hmem)
  · by_contra hUne
    let s : Fin k → Fin k → Prop := fun i j ↦
      ∀ σ₁ σ₂ : (coordPermHom e).range, σ₁ • i₀ = i → σ₂ • i₀ = j → σ₁⁻¹ * σ₂ ∈ U
    have hs_refl : ∀ i : Fin k, s i i := fun i σ₁ σ₂ h₁ h₂ ↦ hlt.le <| by
      rw [MulAction.mem_stabilizer_iff, mul_smul, h₂, inv_smul_eq_iff, h₁]
    have hs_inv : ∀ (g : G) (i j : Fin k),
        s (coordPermHom e g i) (coordPermHom e g j) ↔ s i j := fun g i j ↦ by
      let τ : (coordPermHom e).range := ⟨coordPermHom e g, ⟨g, rfl⟩⟩
      constructor
      · intro h σ₁ σ₂ h₁ h₂
        have h' := h (τ * σ₁) (τ * σ₂) (by rw [mul_smul, h₁]; rfl) (by rw [mul_smul, h₂]; rfl)
        simpa [mul_assoc] using h'
      · intro h σ₁ σ₂ h₁ h₂
        have h' := h (τ⁻¹ * σ₁) (τ⁻¹ * σ₂)
          (by rw [mul_smul, h₁]; exact Equiv.symm_apply_apply (coordPermHom e g) i)
          (by rw [mul_smul, h₂]; exact Equiv.symm_apply_apply (coordPermHom e g) j)
        simpa [mul_assoc] using h'
    let K' : Subgroup (Fin k → T) :=
      { carrier := {f : Fin k → T | ∀ i j : Fin k, s i j → (α i).symm (f i) = (α j).symm (f j)}
        one_mem' := fun _ _ _ ↦ by simp
        mul_mem' := fun {f₁ f₂} h₁ h₂ i j hij ↦ by simp [map_mul, h₁ i j hij, h₂ i j hij]
        inv_mem' := fun {f} hf i j hij ↦ by simp [map_inv, hf i j hij] }
    let E : Subgroup G := (K'.comap e.toMonoidHom).map M.subtype
    have hE_le : E ≤ M := Subgroup.map_subtype_le _
    have hE_norm_stab : ∀ p ∈ MulAction.stabilizer G ω₀, ∀ x ∈ E, p * x * p⁻¹ ∈ E := by
      rintro p hp _ ⟨b, hbK', rfl⟩
      refine ⟨⟨p * b.1 * p⁻¹, hMmin.normal.conj_mem b.1 b.2 p⟩, ?_, rfl⟩
      let πp := coordPermHom e p
      let β : MulAut T := ((α i₀).trans (coordConjAut e p i₀)).trans (α (πp i₀)).symm
      have hβ : ∀ (i : Fin k) (t : T),
          (α (πp i)).symm (coordConjAut e p i (α i t)) = β t := fun i t ↦ by
        let d : M := e.symm (fun l ↦ α l t)
        have hd_stab : d.1 ∈ MulAction.stabilizer G ω₀ := (hdiag d).mpr ⟨t, fun l ↦ by simp [d]⟩
        have hcd_stab : p * d.1 * p⁻¹ ∈ MulAction.stabilizer G ω₀ :=
          (MulAction.stabilizer G ω₀).mul_mem ((MulAction.stabilizer G ω₀).mul_mem hp hd_stab)
            ((MulAction.stabilizer G ω₀).inv_mem hp)
        obtain ⟨t', ht'⟩ := (hdiag ⟨p * d.1 * p⁻¹, hMmin.normal.conj_mem d.1 d.2 p⟩).mp hcd_stab
        have h_at : ∀ l : Fin k, (α (πp l)).symm (coordConjAut e p l (α l t)) = t' := fun l ↦ by
          have h1 := coordPermHom_conj_apply e p d l
          have h2 := ht' (πp l)
          have h3 : e d l = α l t := by simp [d]
          rw [h3] at h1
          have h4 : coordConjAut e p l (α l t) = α (πp l) t' := h1.symm.trans h2
          rw [h4, MulEquiv.symm_apply_apply]
        exact (h_at i).trans (h_at i₀).symm
      intro i' j' hij'
      let i : Fin k := πp⁻¹ i'
      let j : Fin k := πp⁻¹ j'
      have hi' : πp i = i' := by
        change πp (πp⁻¹ i') = i'; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      have hj' : πp j = j' := by
        change πp (πp⁻¹ j') = j'; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      have hij : s i j := (hs_inv p i j).mp (by rwa [hi', hj'])
      have hci : e ⟨p * b.1 * p⁻¹, hMmin.normal.conj_mem b.1 b.2 p⟩ i' =
          coordConjAut e p i (e b i) := by
        have h := coordPermHom_conj_apply e p b i
        change e ⟨p * b.1 * p⁻¹, hMmin.normal.conj_mem b.1 b.2 p⟩ (πp i) = _ at h
        rwa [hi'] at h
      have hcj : e ⟨p * b.1 * p⁻¹, hMmin.normal.conj_mem b.1 b.2 p⟩ j' =
          coordConjAut e p j (e b j) := by
        have h := coordPermHom_conj_apply e p b j
        change e ⟨p * b.1 * p⁻¹, hMmin.normal.conj_mem b.1 b.2 p⟩ (πp j) = _ at h
        rwa [hj'] at h
      change (α i').symm (e ⟨p * b.1 * p⁻¹, _⟩ i') = (α j').symm (e ⟨p * b.1 * p⁻¹, _⟩ j')
      rw [hci, hcj, ← hi', ← hj']
      have h1 := hβ i ((α i).symm (e b i))
      have h2 := hβ j ((α j).symm (e b j))
      rw [MulEquiv.apply_symm_apply] at h1 h2
      have hbij : (α i).symm (e b i) = (α j).symm (e b j) := hbK' i j hij
      rw [h1, h2, hbij]
    let K : Subgroup G :=
      { carrier := {g : G | ∃ x ∈ E, ∃ p ∈ MulAction.stabilizer G ω₀, g = x * p}
        one_mem' := ⟨1, E.one_mem, 1, (MulAction.stabilizer G ω₀).one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨x₁, hx₁, p₁, hp₁, rfl⟩ ⟨x₂, hx₂, p₂, hp₂, rfl⟩
          refine ⟨x₁ * (p₁ * x₂ * p₁⁻¹), E.mul_mem hx₁ (hE_norm_stab p₁ hp₁ x₂ hx₂),
            p₁ * p₂, (MulAction.stabilizer G ω₀).mul_mem hp₁ hp₂, by group⟩
        inv_mem' := by
          rintro _ ⟨x, hx, p, hp, rfl⟩
          refine ⟨p⁻¹ * x⁻¹ * (p⁻¹)⁻¹,
            hE_norm_stab p⁻¹ ((MulAction.stabilizer G ω₀).inv_mem hp) x⁻¹ (E.inv_mem hx),
            p⁻¹, (MulAction.stabilizer G ω₀).inv_mem hp, by group⟩ }
    have hstab_le_K : MulAction.stabilizer G ω₀ ≤ K :=
      fun p hp ↦ ⟨1, E.one_mem, p, hp, (one_mul p).symm⟩
    have hstab_lt_K : MulAction.stabilizer G ω₀ < K := by
      refine lt_of_le_of_ne hstab_le_K fun hEq ↦ ?_
      have hnot_top : ∃ σ : (coordPermHom e).range, σ ∉ U := by
        by_contra hall; push Not at hall
        exact hUne (top_unique fun σ _ ↦ hall σ)
      obtain ⟨σ, hσU⟩ := hnot_top
      have hns : ¬ s i₀ (σ • i₀) := fun hs ↦ hσU (by
        simpa using hs 1 σ (one_smul _ _) rfl)
      have : Nontrivial T := inferInstance
      obtain ⟨t, ht⟩ := exists_ne (1 : T)
      let f : Fin k → T := fun j ↦ if s i₀ j then α j t else 1
      have hfK' : f ∈ K' := fun i j hij ↦ by
        have hiff : s i₀ i ↔ s i₀ j := by
          constructor
          · intro h0i σ₁ σ₂ h₁ h₂
            obtain ⟨τ, hτ⟩ := @MulAction.exists_smul_eq _ _ _ htr i₀ i
            have h1 := h0i σ₁ τ h₁ hτ
            have h2 := hij τ σ₂ hτ h₂
            simpa [mul_assoc] using U.mul_mem h1 h2
          · intro h0j σ₁ σ₂ h₁ h₂
            obtain ⟨τ, hτ⟩ := @MulAction.exists_smul_eq _ _ _ htr i₀ j
            have h1 := h0j σ₁ τ h₁ hτ
            have h2 := hij σ₂ τ h₂ hτ
            simpa [mul_assoc] using U.mul_mem h1 (U.inv_mem h2)
        by_cases hi : s i₀ i
        · have hj : s i₀ j := hiff.mp hi
          simp [f, hi, hj]
        · have hj : ¬ s i₀ j := fun h ↦ hi (hiff.mpr h)
          simp [f, hi, hj]
      let b : M := e.symm f
      have hbK : b.1 ∈ K := ⟨b.1, ⟨b, by simpa [b] using hfK', rfl⟩,
        1, (MulAction.stabilizer G ω₀).one_mem, (mul_one b.1).symm⟩
      have hb_stab : b.1 ∈ MulAction.stabilizer G ω₀ := hEq ▸ hbK
      obtain ⟨t₀, ht₀⟩ := (hdiag b).mp hb_stab
      have h1 : t₀ = t := by
        have := ht₀ i₀
        simp only [b, MulEquiv.apply_symm_apply, f, hs_refl i₀, ite_true] at this
        exact (α i₀).injective this.symm
      have h2 : t₀ = 1 := by
        have := ht₀ (σ • i₀)
        simp only [b, MulEquiv.apply_symm_apply, f, hns, ite_false] at this
        exact (α (σ • i₀)).injective (by simpa [map_one] using this.symm)
      exact ht (h1.symm.trans h2)
    have hK_top : K = ⊤ :=
      (MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G ω₀).2 K hstab_lt_K
    obtain ⟨u, huU, huNot⟩ := IsConcreteLE.exists_of_lt hlt
    have hs_u : s i₀ (u • i₀) := fun σ₁ σ₂ h₁ h₂ ↦ by
      have h1 : σ₁ ∈ MulAction.stabilizer (coordPermHom e).range i₀ := h₁
      have h2 : u⁻¹ * σ₂ ∈ MulAction.stabilizer (coordPermHom e).range i₀ := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, h₂, inv_smul_smul]
      have hmem : σ₁⁻¹ * σ₂ = σ₁⁻¹ * u * (u⁻¹ * σ₂) := by group
      rw [hmem]
      exact U.mul_mem (U.mul_mem (U.inv_mem (hlt.le h1)) huU) (hlt.le h2)
    have hu_ne : u • i₀ ≠ i₀ := huNot
    have : Nontrivial T := inferInstance
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    let b : M := e.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i₀ t)
    have hbK : b.1 ∈ K := hK_top.symm ▸ Subgroup.mem_top b.1
    obtain ⟨x, hxE, p, hp, hbp⟩ := hbK
    have hpM : p ∈ M := by
      have : p = x⁻¹ * b.1 := by rw [hbp, inv_mul_cancel_left]
      exact this ▸ M.mul_mem (M.inv_mem (hE_le hxE)) b.2
    have hpE : p ∈ E := by
      obtain ⟨t', ht'⟩ := (hdiag ⟨p, hpM⟩).mp hp
      refine ⟨⟨p, hpM⟩, fun i j _ ↦ ?_, rfl⟩
      change (α i).symm (e ⟨p, hpM⟩ i) = (α j).symm (e ⟨p, hpM⟩ j)
      rw [ht' i, ht' j, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    have hbE : b.1 ∈ E := hbp ▸ E.mul_mem hxE hpE
    obtain ⟨b', hb'K', hbb'⟩ := hbE
    have hEq_b : b' = b := Subtype.ext hbb'
    rw [hEq_b] at hb'K'
    have hcontra : (α i₀).symm (e b i₀) = (α (u • i₀)).symm (e b (u • i₀)) :=
      hb'K' i₀ (u • i₀) hs_u
    simp only [b, MulEquiv.apply_symm_apply, MonoidHom.mulSingle_apply,
      Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hu_ne, map_one] at hcontra
    exact ht ((α i₀).symm.injective (by simpa [map_one] using hcontra))

end SimpleDiagonalPrimitivity

end Subgroup

/-! ### 4. Equivariant block partitions for compound diagonal actions -/

namespace MulAction

section BlockPartition

/-- Given a transitive group action $\pi \colon G \to \mathrm{Sym}(k)$ and a proper nontrivial
$G$-invariant equivalence relation $r$ on `Fin k`, construct an explicit block equivalence
`Fin k ≃ Fin m × Fin ℓ` ($m, \ell \ge 2$, $k = m \ell$) together with the induced transitive
action on blocks `Fin m` and block-fiber bijections. -/
theorem exists_blockEquiv_of_invariant_setoid {G : Type*} [Group G] {k : ℕ} (hk : 2 ≤ k)
    (π : G →* Equiv.Perm (Fin k)) (hπ_tr : IsPretransitive π.range (Fin k))
    (r : Setoid (Fin k)) (hinv : ∀ (g : G) (i j : Fin k), r.r (π g i) (π g j) ↔ r.r i j)
    (hnot_univ : ∃ i j : Fin k, ¬ r.r i j) (hnot_eq : ∃ i j : Fin k, i ≠ j ∧ r.r i j) :
    ∃ (m ℓ : ℕ) (eIdx : Fin k ≃ Fin m × Fin ℓ) (πb : G →* Equiv.Perm (Fin m))
      (σ : G → Fin m → Equiv.Perm (Fin ℓ)),
      2 ≤ m ∧ 2 ≤ ℓ ∧ k = m * ℓ ∧
      (∀ i j : Fin k, r.r i j ↔ (eIdx i).1 = (eIdx j).1) ∧
      IsPretransitive πb.range (Fin m) ∧
      (∀ g : G, π g = 1 → πb g = 1) ∧
      (∀ (g : G) (a : Fin m) (j : Fin ℓ),
        eIdx (π g (eIdx.symm (a, j))) = (πb g a, σ g a j)) ∧
      (∀ (a : Fin m) (j₁ j₂ : Fin ℓ), ∃ g : G, πb g a = a ∧ σ g a j₁ = j₂) := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  let Q := Quotient r
  let m : ℕ := Nat.card Q
  have hm : 2 ≤ m := by
    obtain ⟨i, j, hij⟩ := hnot_univ
    have : Nontrivial Q := ⟨Quotient.mk r i, Quotient.mk r j, fun h ↦ hij (Quotient.exact h)⟩
    exact Finite.one_lt_card
  let B₀ := {j : Fin k // r.r i₀ j}
  let ℓ : ℕ := Nat.card B₀
  have hℓ : 2 ≤ ℓ := by
    obtain ⟨i, j, hne, hij⟩ := hnot_eq
    obtain ⟨⟨τ, g, hg⟩, hτ⟩ := @exists_smul_eq _ _ _ hπ_tr i i₀
    have hgi : π g i = i₀ := by simpa [← hg] using hτ
    have hgj_r : r.r i₀ (π g j) := hgi ▸ (hinv g i j).mpr hij
    have hgj_ne : π g j ≠ i₀ := fun heq ↦ hne ((π g).injective (hgi.trans heq.symm))
    have : Nontrivial B₀ := ⟨⟨i₀, r.iseqv.refl i₀⟩, ⟨π g j, hgj_r⟩,
      fun h ↦ hgj_ne (congrArg Subtype.val h).symm⟩
    exact Finite.one_lt_card
  let eQ : Fin m ≃ Q := (Finite.equivFin Q).symm
  let eB₀ : Fin ℓ ≃ B₀ := (Finite.equivFin B₀).symm
  have hrep : ∀ a : Fin m, ∃ g : G, Quotient.mk r (π g i₀) = eQ a := fun a ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (eQ a)
    obtain ⟨⟨τ, g, hg⟩, hτ⟩ := @exists_smul_eq _ _ _ hπ_tr i₀ x
    have hgx : π g i₀ = x := by simpa [← hg] using hτ
    exact ⟨g, hgx ▸ hx⟩
  let rep : Fin m → G := fun a ↦ (hrep a).choose
  have hrep_spec : ∀ a : Fin m, Quotient.mk r (π (rep a) i₀) = eQ a := fun a ↦ (hrep a).choose_spec
  let toFinK : Fin m × Fin ℓ → Fin k := fun p ↦ π (rep p.1) (eB₀ p.2).1
  have htoFinK_cls : ∀ (a : Fin m) (j : Fin ℓ), Quotient.mk r (toFinK (a, j)) = eQ a := fun a j ↦ by
    rw [← hrep_spec a]
    exact Quotient.sound (r.iseqv.symm ((hinv (rep a) i₀ (eB₀ j).1).mpr (eB₀ j).2))
  have htoFinK_bij : Function.Bijective toFinK := by
    constructor
    · rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ hEq
      have ha : a₁ = a₂ := eQ.injective <| by
        rw [← htoFinK_cls a₁ j₁, ← htoFinK_cls a₂ j₂, hEq]
      subst ha
      have hj : j₁ = j₂ := eB₀.injective (Subtype.ext ((π (rep a₁)).injective hEq))
      exact Prod.ext rfl hj
    · intro x
      let a : Fin m := eQ.symm (Quotient.mk r x)
      have hrx : r.r (π (rep a) i₀) x := Quotient.exact <| by
        rw [hrep_spec a, Equiv.apply_symm_apply]
      have hpre : r.r i₀ ((π (rep a))⁻¹ x) := by
        have h := (hinv (rep a) i₀ ((π (rep a))⁻¹ x)).mp
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
        exact h hrx
      refine ⟨(a, eB₀.symm ⟨(π (rep a))⁻¹ x, hpre⟩), ?_⟩
      change π (rep a) (eB₀ (eB₀.symm ⟨(π (rep a))⁻¹ x, hpre⟩)).1 = x
      simp [Equiv.Perm.inv_def]
  let eIdx : Fin k ≃ Fin m × Fin ℓ := (Equiv.ofBijective toFinK htoFinK_bij).symm
  have hk_eq : k = m * ℓ := by
    have h := Nat.card_congr eIdx
    simpa [Nat.card_fin, Nat.card_prod] using h
  have hr_iff : ∀ i j : Fin k, r.r i j ↔ (eIdx i).1 = (eIdx j).1 := fun i j ↦ by
    have hq : ∀ x : Fin k, Quotient.mk r x = eQ (eIdx x).1 := fun x ↦ by
      have hx : toFinK (eIdx x) = x := (Equiv.ofBijective toFinK htoFinK_bij).apply_symm_apply x
      exact (congrArg (Quotient.mk r) hx.symm).trans (htoFinK_cls (eIdx x).1 (eIdx x).2)
    constructor
    · intro hij
      exact eQ.injective (by rw [← hq i, ← hq j]; exact Quotient.sound hij)
    · intro hEq
      exact Quotient.exact (by rw [hq i, hq j, hEq])
  let actQ (g : G) (a : Fin m) : Fin m := (eIdx (π g (eIdx.symm (a, ⟨0, by omega⟩)))).1
  have hactQ_indep : ∀ (g : G) (a : Fin m) (j : Fin ℓ),
      (eIdx (π g (eIdx.symm (a, j)))).1 = actQ g a := fun g a j ↦ by
    refine (hr_iff _ _).mp ((hinv g _ _).mpr ((hr_iff _ _).mpr ?_))
    simp
  let πb : G →* Equiv.Perm (Fin m) :=
    { toFun := fun g ↦
        { toFun := actQ g
          invFun := actQ g⁻¹
          left_inv := fun a ↦ by
            have h1 := hactQ_indep g⁻¹ (actQ g a) (eIdx (π g (eIdx.symm (a, ⟨0, by omega⟩)))).2
            rw [← h1]
            have h2 : eIdx.symm (actQ g a, (eIdx (π g (eIdx.symm (a, ⟨0, by omega⟩)))).2) =
                π g (eIdx.symm (a, ⟨0, by omega⟩)) := by
              change eIdx.symm (eIdx (π g (eIdx.symm (a, ⟨0, by omega⟩)))) = _
              exact Equiv.symm_apply_apply eIdx _
            rw [h2, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          right_inv := fun a ↦ by
            have h1 := hactQ_indep g (actQ g⁻¹ a) (eIdx (π g⁻¹ (eIdx.symm (a, ⟨0, by omega⟩)))).2
            rw [← h1]
            have h2 : eIdx.symm (actQ g⁻¹ a, (eIdx (π g⁻¹ (eIdx.symm (a, ⟨0, by omega⟩)))).2) =
                π g⁻¹ (eIdx.symm (a, ⟨0, by omega⟩)) := by
              change eIdx.symm (eIdx (π g⁻¹ (eIdx.symm (a, ⟨0, by omega⟩)))) = _
              exact Equiv.symm_apply_apply eIdx _
            rw [h2, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
      map_one' := Equiv.ext fun a ↦ by simp [actQ]
      map_mul' := fun g₁ g₂ ↦ Equiv.ext fun a ↦ by
        change actQ (g₁ * g₂) a = actQ g₁ (actQ g₂ a)
        have h1 := hactQ_indep g₁ (actQ g₂ a) (eIdx (π g₂ (eIdx.symm (a, ⟨0, by omega⟩)))).2
        rw [← h1]
        have h2 : eIdx.symm (actQ g₂ a, (eIdx (π g₂ (eIdx.symm (a, ⟨0, by omega⟩)))).2) =
            π g₂ (eIdx.symm (a, ⟨0, by omega⟩)) := by
          change eIdx.symm (eIdx (π g₂ (eIdx.symm (a, ⟨0, by omega⟩)))) = _
          exact Equiv.symm_apply_apply eIdx _
        rw [h2]
        simp [actQ, map_mul] }
  let σ (g : G) (a : Fin m) : Equiv.Perm (Fin ℓ) :=
    { toFun := fun j ↦ (eIdx (π g (eIdx.symm (a, j)))).2
      invFun := fun j ↦ (eIdx (π g⁻¹ (eIdx.symm (πb g a, j)))).2
      left_inv := fun j ↦ by
        change (eIdx (π g⁻¹ (eIdx.symm (πb g a, (eIdx (π g (eIdx.symm (a, j)))).2)))).2 = j
        have h1 : (πb g a, (eIdx (π g (eIdx.symm (a, j)))).2) =
            eIdx (π g (eIdx.symm (a, j))) := Prod.ext (hactQ_indep g a j).symm rfl
        rw [h1, Equiv.symm_apply_apply, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
          Equiv.apply_symm_apply]
      right_inv := fun j ↦ by
        change (eIdx (π g (eIdx.symm (a, (eIdx (π g⁻¹ (eIdx.symm (πb g a, j)))).2)))).2 = j
        have h1 : (a, (eIdx (π g⁻¹ (eIdx.symm (πb g a, j)))).2) =
            eIdx (π g⁻¹ (eIdx.symm (πb g a, j))) := by
          refine Prod.ext ?_ rfl
          have h2 := hactQ_indep g⁻¹ (πb g a) j
          have h3 : actQ g⁻¹ (πb g a) = a := by
            change (πb g⁻¹) (πb g a) = a
            rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          exact (h2.trans h3).symm
        rw [h1, Equiv.symm_apply_apply, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] }
  have hπb_tr : IsPretransitive πb.range (Fin m) := ⟨fun a b ↦ by
    obtain ⟨⟨τ, g, hg⟩, hτ⟩ := @exists_smul_eq _ _ _ hπ_tr
      (eIdx.symm (a, ⟨0, by omega⟩)) (eIdx.symm (b, ⟨0, by omega⟩))
    have hge : π g (eIdx.symm (a, ⟨0, by omega⟩)) = eIdx.symm (b, ⟨0, by omega⟩) := by
      simpa [← hg] using hτ
    refine ⟨⟨πb g, ⟨g, rfl⟩⟩, ?_⟩
    change actQ g a = b
    simp [actQ, hge]⟩
  have hπb_one : ∀ g : G, π g = 1 → πb g = 1 := fun g hg ↦ Equiv.ext fun a ↦ by
    change actQ g a = a
    simp [actQ, hg]
  have hpair : ∀ (g : G) (a : Fin m) (j : Fin ℓ),
      eIdx (π g (eIdx.symm (a, j))) = (πb g a, σ g a j) := fun g a j ↦
    Prod.ext (hactQ_indep g a j) rfl
  have hfiber_tr : ∀ (a : Fin m) (j₁ j₂ : Fin ℓ), ∃ g : G, πb g a = a ∧ σ g a j₁ = j₂ :=
    fun a j₁ j₂ ↦ by
      obtain ⟨⟨τ, g, hg⟩, hτ⟩ := @exists_smul_eq _ _ _ hπ_tr
        (eIdx.symm (a, j₁)) (eIdx.symm (a, j₂))
      have hge : π g (eIdx.symm (a, j₁)) = eIdx.symm (a, j₂) := by
        simpa [← hg] using hτ
      have hp := hpair g a j₁
      rw [hge, Equiv.apply_symm_apply] at hp
      exact ⟨g, (congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
  exact ⟨m, ℓ, eIdx, πb, σ, hm, hℓ, hk_eq, hr_iff, hπb_tr, hπb_one, hpair, hfiber_tr⟩

end BlockPartition

/-! ### 5. Holomorph-simple outer-automorphism embedding -/

section HolomorphSimpleOutAut

/-- For finite faithful quasiprimitive $(G, \Omega)$ with two distinct minimal normal subgroups
$M \neq N$, the quotient $G / \mathrm{Soc}(G)$ embeds injectively into $\mathrm{Out}(M)$. -/
theorem exists_inj_outAut_of_two_minimalNormal {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Nontrivial Ω] [IsQuasiPreprimitive G Ω] {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M) (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (hne : M ≠ N) :
    ∃ φ : (G ⧸ Subgroup.socle G) →* MulAut.OutAut M, Function.Injective φ := by
  have : M.Normal := hM.normal
  have : N.Normal := hN.normal
  let ψ : G →* MulAut.OutAut M :=
    (QuotientGroup.mk' (MulAut.innerAut M)).comp (MulAut.conjNormal (H := M))
  have hker : ψ.ker = Subgroup.socle G := by
    rw [socle_eq_sup_of_isMinimalNormal_of_ne Ω hM hN hne]
    ext g
    simp only [ψ, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      have hcent : m.1⁻¹ * g ∈ Subgroup.centralizer (M : Set G) :=
        Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
          have hx' := congrArg (fun f : MulAut M ↦ (f ⟨x, hx⟩ : G)) hm
          change m.1 * x * m.1⁻¹ = g * x * g⁻¹ at hx'
          have h1 : m.1⁻¹ * g * x = x * (m.1⁻¹ * g) := by
            have := congrArg (fun z ↦ m.1⁻¹ * z * g) hx'
            simpa [mul_assoc] using this.symm
          exact h1.symm
      rw [centralizer_eq_of_isMinimalNormal_of_ne Ω hM hN hne] at hcent
      have hg : g = m.1 * (m.1⁻¹ * g) := by simp
      exact hg ▸ Subgroup.mul_mem _
        ((le_sup_left : M ≤ M ⊔ N) m.2) ((le_sup_right : N ≤ M ⊔ N) hcent)
    · intro hg
      have hSoc : Subgroup.socle G = M ⊔ N := socle_eq_sup_of_isMinimalNormal_of_ne Ω hM hN hne
      let eProd := prodMulEquivSocle (Ω := Ω) hM hN hne
      obtain ⟨⟨m, n⟩, hmn⟩ := eProd.surjective ⟨g, hSoc.symm ▸ hg⟩
      have hgeq : g = m.1 * n.1 := (congrArg Subtype.val hmn).symm
      rw [hgeq]
      refine ⟨m, MulEquiv.ext fun x ↦ Subtype.ext ?_⟩
      have hcomm : n.1 * x.1 = x.1 * n.1 :=
        (Subgroup.mem_centralizer_iff.mp (hM.le_centralizer_of_ne hN hne n.2) x.1 x.2).symm
      change m.1 * x.1 * m.1⁻¹ = (m.1 * n.1) * x.1 * (m.1 * n.1)⁻¹
      calc m.1 * x.1 * m.1⁻¹ = m.1 * (x.1 * n.1 * n.1⁻¹) * m.1⁻¹ := by simp [mul_assoc]
        _ = m.1 * (n.1 * x.1 * n.1⁻¹) * m.1⁻¹ := by rw [hcomm]
        _ = (m.1 * n.1) * x.1 * (m.1 * n.1)⁻¹ := by simp [mul_assoc]
  exact ⟨(QuotientGroup.kerLift ψ).comp (QuotientGroup.quotientMulEquivOfEq hker.symm).toMonoidHom,
    (QuotientGroup.kerLift_injective ψ).comp
      (QuotientGroup.quotientMulEquivOfEq hker.symm).injective⟩

end HolomorphSimpleOutAut

/-! ### 6. Holomorph-affine semidirect realization -/

section HolomorphAffineRealization

/-- For finite faithful primitive $(G, \Omega)$ with minimal normal elementary abelian regular socle
$\mathrm{Soc}(G) \simeq^* (\mathrm{Fin}(k) \to \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}))$,
$(G, \Omega)$ is permutationally equivalent to $\mathbb{F}_p^k \rtimes G_0 \le
\mathrm{AGL}_k(\mathbb{F}_p)$ for an irreducible linear subgroup
$G_0 \le \mathrm{GL}_k(\mathbb{F}_p)$. -/
theorem exists_agl_semidirect_of_elementaryAbelian_socle {G Ω : Type*} [Group G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω]
    (hSocMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G))
    (hReg : IsRegular (Subgroup.socle G) Ω)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (e : Subgroup.socle G ≃* (Fin k → Multiplicative (ZMod p))) :
    ∃ (G₀ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin k → ZMod p)))
      (eG : G ≃* AffineGeneralLinearGroup.semidirectSubgroup G₀) (eΩ : Ω ≃ (Fin k → ZMod p)),
      AffineGeneralLinearGroup.IsIrreducibleLinearSubgroup G₀ ∧
      ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ω₀⟩ : Nonempty Ω := inferInstance
  let V := Fin k → ZMod p
  let toVec : Subgroup.socle G ≃* Multiplicative V := e.trans
    { toFun := fun f ↦ Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
      invFun := fun v i ↦ Multiplicative.ofAdd (Multiplicative.toAdd v i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hSocComm : IsMulCommutative (Subgroup.socle G) :=
    .of_comm fun a b ↦ toVec.injective (by rw [map_mul, map_mul, mul_comm])
  let conjV (g : G) : V → V := fun v ↦
    Multiplicative.toAdd (toVec ⟨g * (toVec.symm (Multiplicative.ofAdd v)).1 * g⁻¹,
      Subgroup.instNormalSocle.conj_mem _ (toVec.symm (Multiplicative.ofAdd v)).2 g⟩)
  have hconjV_add : ∀ (g : G) (v w : V), conjV g (v + w) = conjV g v + conjV g w := fun g v w ↦ by
    have hmul : g * (toVec.symm (Multiplicative.ofAdd (v + w))).1 * g⁻¹ =
        (g * (toVec.symm (Multiplicative.ofAdd v)).1 * g⁻¹) *
          (g * (toVec.symm (Multiplicative.ofAdd w)).1 * g⁻¹) := by
      have h1 : toVec.symm (Multiplicative.ofAdd (v + w)) =
          toVec.symm (Multiplicative.ofAdd v) * toVec.symm (Multiplicative.ofAdd w) := by
        rw [ofAdd_add, map_mul]
      rw [h1]; simp [mul_assoc]
    have hsub : (⟨g * (toVec.symm (Multiplicative.ofAdd (v + w))).1 * g⁻¹,
        Subgroup.instNormalSocle.conj_mem _ (toVec.symm (Multiplicative.ofAdd (v + w))).2 g⟩ :
          Subgroup.socle G) =
        ⟨g * (toVec.symm (Multiplicative.ofAdd v)).1 * g⁻¹,
          Subgroup.instNormalSocle.conj_mem _ (toVec.symm (Multiplicative.ofAdd v)).2 g⟩ *
        ⟨g * (toVec.symm (Multiplicative.ofAdd w)).1 * g⁻¹,
          Subgroup.instNormalSocle.conj_mem _ (toVec.symm (Multiplicative.ofAdd w)).2 g⟩ :=
      Subtype.ext hmul
    simp only [conjV, hsub, map_mul, toAdd_mul]
  have hconjV_smul : ∀ (g : G) (r : ZMod p) (v : V), conjV g (r • v) = r • conjV g v := by
    intro g r v
    let f : V →+ V := AddMonoidHom.mk' (conjV g) (hconjV_add g)
    have hr : r = (r.val : ZMod p) := (ZMod.natCast_zmod_val r).symm
    have hnat : ∀ (n : ℕ) (x : V), (n : ZMod p) • x = n • x := fun n x ↦
      Nat.cast_smul_eq_nsmul (ZMod p) n x
    calc conjV g (r • v) = f ((r.val : ZMod p) • v) := by rw [← hr]; rfl
      _ = f (r.val • v) := by rw [hnat]
      _ = r.val • f v := map_nsmul f r.val v
      _ = (r.val : ZMod p) • conjV g v := (hnat _ _).symm
      _ = r • conjV g v := by rw [← hr]
  have hconjV_one : ∀ v : V, conjV 1 v = v := fun v ↦ by simp [conjV]
  have hconjV_mul : ∀ (g₁ g₂ : G) (v : V), conjV (g₁ * g₂) v = conjV g₁ (conjV g₂ v) :=
    fun g₁ g₂ v ↦ by
      have hsub : (⟨(g₁ * g₂) * (toVec.symm (Multiplicative.ofAdd v)).1 * (g₁ * g₂)⁻¹,
          Subgroup.instNormalSocle.conj_mem _ (toVec.symm (Multiplicative.ofAdd v)).2 (g₁ * g₂)⟩ :
            Subgroup.socle G) =
          ⟨g₁ * (toVec.symm (Multiplicative.ofAdd (conjV g₂ v))).1 * g₁⁻¹,
            Subgroup.instNormalSocle.conj_mem _
              (toVec.symm (Multiplicative.ofAdd (conjV g₂ v))).2 g₁⟩ := by
        refine Subtype.ext ?_
        simp only [conjV, ofAdd_toAdd, MulEquiv.symm_apply_apply]
        group
      simp only [conjV, hsub]
  let ρ : G →* LinearMap.GeneralLinearGroup (ZMod p) V :=
    { toFun := fun g ↦ LinearMap.GeneralLinearGroup.ofLinearEquiv
        { toFun := conjV g
          invFun := conjV g⁻¹
          left_inv := fun v ↦ by rw [← hconjV_mul, inv_mul_cancel, hconjV_one]
          right_inv := fun v ↦ by rw [← hconjV_mul, mul_inv_cancel, hconjV_one]
          map_add' := hconjV_add g
          map_smul' := hconjV_smul g }
      map_one' := Units.ext (LinearMap.ext hconjV_one)
      map_mul' := fun g₁ g₂ ↦ Units.ext (LinearMap.ext (hconjV_mul g₁ g₂)) }
  have hρ_apply : ∀ (g : G) (v : V), (ρ g) • v = conjV g v := fun _ _ ↦ rfl
  have hρ_soc : ∀ b : Subgroup.socle G, ρ b.1 = 1 := fun b ↦ Units.ext (LinearMap.ext fun v ↦ by
    change conjV b.1 v = v
    let x := toVec.symm (Multiplicative.ofAdd v)
    have hcomm : b.1 * x.1 * b.1⁻¹ = x.1 := by
      have h := congrArg Subtype.val (mul_comm' b x)
      change b.1 * x.1 = x.1 * b.1 at h
      rw [h, mul_inv_cancel_right]
    have hsub : (⟨b.1 * x.1 * b.1⁻¹, Subgroup.instNormalSocle.conj_mem _ x.2 b.1⟩ :
        Subgroup.socle G) = x := Subtype.ext hcomm
    simp [conjV, x, hsub])
  let G₀ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) V) := ρ.range
  let eΩ : Ω ≃ V := (hReg.orbitEquiv ω₀).symm.trans (toVec.toEquiv.trans Multiplicative.toAdd)
  have heΩ_smul : ∀ b : Subgroup.socle G, eΩ (b.1 • ω₀) = Multiplicative.toAdd (toVec b) :=
    fun b ↦ by
      change Multiplicative.toAdd (toVec ((hReg.orbitEquiv ω₀).symm ((hReg.orbitEquiv ω₀) b))) = _
      rw [(hReg.orbitEquiv ω₀).symm_apply_apply b]
  let ψFun : G → AffineGeneralLinearGroup.semidirectSubgroup G₀ :=
    fun g ↦ ⟨⟨eΩ (g • ω₀), ρ g⟩, ⟨g, rfl⟩⟩
  have hψ_smul : ∀ (g : G) (ω : Ω), eΩ (g • ω) = (ψFun g) • eΩ ω := fun g ω ↦ by
    obtain ⟨b, rfl⟩ := @exists_smul_eq _ _ _ hReg.isPretransitive ω₀ ω
    obtain ⟨c, hc⟩ := @exists_smul_eq _ _ _ hReg.isPretransitive ω₀ (g • ω₀)
    change c.1 • ω₀ = g • ω₀ at hc
    change eΩ (g • (b.1 • ω₀)) = (ψFun g) • eΩ (b.1 • ω₀)
    have heq : g • (b.1 • ω₀) =
        (c * ⟨g * b.1 * g⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 g⟩).1 • ω₀ := by
      have hcomm := congrArg Subtype.val
        (mul_comm' c ⟨g * b.1 * g⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 g⟩)
      change c.1 * (g * b.1 * g⁻¹) = (g * b.1 * g⁻¹) * c.1 at hcomm
      change g • (b.1 • ω₀) = (c.1 * (g * b.1 * g⁻¹)) • ω₀
      rw [hcomm, mul_smul, hc, mul_smul, mul_smul, inv_smul_smul]
    rw [heq, heΩ_smul, map_mul, toAdd_mul]
    change Multiplicative.toAdd (toVec c) +
        Multiplicative.toAdd (toVec ⟨g * b.1 * g⁻¹, _⟩) =
      eΩ (g • ω₀) + (ρ g) • eΩ (b.1 • ω₀)
    rw [← hc, heΩ_smul c, heΩ_smul b, hρ_apply]
    congr 1
    simp only [conjV, ofAdd_toAdd, MulEquiv.symm_apply_apply]
  let ψ : G →* AffineGeneralLinearGroup.semidirectSubgroup G₀ :=
    { toFun := ψFun
      map_one' := Subtype.ext (eq_of_smul_eq_smul fun v ↦ by
        obtain ⟨ω, rfl⟩ := eΩ.surjective v
        change (ψFun 1) • eΩ ω = (1 : AffineGeneralLinearGroup (ZMod p) V) • eΩ ω
        rw [← hψ_smul, one_smul, one_smul])
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (eq_of_smul_eq_smul fun v ↦ by
        obtain ⟨ω, rfl⟩ := eΩ.surjective v
        change (ψFun (g₁ * g₂)) • eΩ ω = ((ψFun g₁) * (ψFun g₂)) • eΩ ω
        rw [← hψ_smul, mul_smul, mul_smul, hψ_smul, hψ_smul]) }
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · intro g₁ g₂ hEq
      exact eq_of_smul_eq_smul fun ω ↦ eΩ.injective (by
        rw [hψ_smul, hψ_smul]; exact congrArg (· • eΩ ω) hEq)
    · rintro ⟨⟨v, A⟩, ⟨g, hg⟩⟩
      let b : Subgroup.socle G := toVec.symm (Multiplicative.ofAdd (v - eΩ (g • ω₀)))
      refine ⟨b.1 * g, Subtype.ext (AffineGeneralLinearGroup.ext ?_ ?_)⟩
      · change eΩ ((b.1 * g) • ω₀) = v
        obtain ⟨c, hc⟩ := @exists_smul_eq _ _ _ hReg.isPretransitive ω₀ (g • ω₀)
        change c.1 • ω₀ = g • ω₀ at hc
        rw [mul_smul, ← hc, ← mul_smul]
        change eΩ ((b * c).1 • ω₀) = v
        rw [heΩ_smul, map_mul, toAdd_mul]
        simp [b, ← hc, heΩ_smul c]
      · change ρ (b.1 * g) = A
        rw [map_mul, hρ_soc b, one_mul, hg]; rfl
  have hIrr : AffineGeneralLinearGroup.IsIrreducibleLinearSubgroup G₀ := by
    have hV_nt : Nontrivial V := by
      have : Nontrivial (ZMod p) := inferInstance
      let i₀ : Fin k := ⟨0, by omega⟩
      exact ⟨0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h i₀)⟩
    refine ⟨hV_nt, fun W hW ↦ ?_⟩
    let K : Subgroup G :=
      { carrier := {x : G | ∃ h : x ∈ Subgroup.socle G,
          Multiplicative.toAdd (toVec ⟨x, h⟩) ∈ W}
        one_mem' := ⟨one_mem _, by
          change Multiplicative.toAdd (toVec 1) ∈ W; simp [map_one]⟩
        mul_mem' := by
          rintro x y ⟨hx, hxw⟩ ⟨hy, hyw⟩
          refine ⟨mul_mem hx hy, ?_⟩
          have h1 : (⟨x * y, mul_mem hx hy⟩ : Subgroup.socle G) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
          simpa only [h1, map_mul, toAdd_mul] using W.add_mem hxw hyw
        inv_mem' := by
          rintro x ⟨hx, hxw⟩
          refine ⟨inv_mem hx, ?_⟩
          have h1 : (⟨x⁻¹, inv_mem hx⟩ : Subgroup.socle G) =
              (⟨x, hx⟩ : Subgroup.socle G)⁻¹ := rfl
          simpa only [h1, map_inv, toAdd_inv] using W.neg_mem hxw }
    have hK_le : K ≤ Subgroup.socle G := fun _ ⟨h, _⟩ ↦ h
    have hK_norm : K.Normal := ⟨by
      rintro x ⟨hx, hxw⟩ g
      refine ⟨Subgroup.instNormalSocle.conj_mem x hx g, ?_⟩
      have hmem : ρ g ∈ G₀ := ⟨g, rfl⟩
      have hstep : Multiplicative.toAdd (toVec ⟨g * x * g⁻¹,
          Subgroup.instNormalSocle.conj_mem x hx g⟩) =
          (ρ g) • Multiplicative.toAdd (toVec ⟨x, hx⟩) := by
        rw [hρ_apply]
        simp only [conjV, ofAdd_toAdd, MulEquiv.symm_apply_apply]
      rw [hstep]
      exact hW (ρ g) hmem _ hxw⟩
    rcases hSocMin.eq_bot_or_eq_self hK_norm hK_le with hbot | htop
    · left
      refine eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot (ZMod p)).mpr ?_
      let b : Subgroup.socle G := toVec.symm (Multiplicative.ofAdd v)
      have hbK : b.1 ∈ K := ⟨b.2, by simpa [b] using hv⟩
      rw [hbot, Subgroup.mem_bot] at hbK
      have hb1 : b = 1 := Subtype.ext hbK
      have := congrArg (fun x ↦ Multiplicative.toAdd (toVec x)) hb1
      simpa [b] using this
    · right
      refine eq_top_iff.mpr fun v _ ↦ ?_
      let b : Subgroup.socle G := toVec.symm (Multiplicative.ofAdd v)
      have hbK : b.1 ∈ K := htop.symm ▸ b.2
      obtain ⟨_, hbw⟩ := hbK
      simpa [b] using hbw
  exact ⟨G₀, MulEquiv.ofBijective ψ hψ_bij, eΩ, hIrr, hψ_smul⟩

end HolomorphAffineRealization

/-! ### 7. Twisted-wreath realization for regular nonabelian direct-power socles -/

section TwistedWreathRealization

/-- For finite faithful primitive $(G, \Omega)$ with regular minimal normal socle
$\mathrm{Soc}(G) \simeq^* (\mathrm{Fin}(k) \to T)$ ($k \ge 2$, $T$ nonabelian simple),
$(G, \Omega)$ is permutationally equivalent to B. H. Neumann's twisted wreath product
$T \;\mathrm{twr}_\varphi\; P$ with $P = G_{\omega_0}$ acting transitively on `Fin k`. -/
theorem exists_twistedWreath_equiv_of_regular_finPi_socle {G Ω : Type*} [Group G] [MulAction G Ω]
    [Nontrivial Ω] (hSocMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G))
    (hReg : IsRegular (Subgroup.socle G) Ω) {k : ℕ} (hk : 2 ≤ k) (T : Subgroup G)
    [Group.IsNonabelianSimple T] (e : Subgroup.socle G ≃* (Fin k → T)) :
    ∃ (P : Subgroup G) (act : P →* Equiv.Perm (Fin k)),
      IsPretransitive act.range (Fin k) ∧
      ∃ (i₀ : Fin k) (Q : Subgroup P) (φ : Q →* MulAut T)
        (eG : G ≃* TwistedWreathProduct φ) (eΩ : Ω ≃ twistedWreathBase φ),
        (∀ p : P, p ∈ Q ↔ act p i₀ = i₀) ∧
        ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := inferInstance
  let P : Subgroup G := stabilizer G ω₀
  let act : P →* Equiv.Perm (Fin k) := (Subgroup.coordPermHom e).comp P.subtype
  have htr_all := Subgroup.isPretransitive_coordPermHom_range e hSocMin
  have htr_act : IsPretransitive act.range (Fin k) := ⟨fun i j ↦ by
    obtain ⟨⟨σ, g, hg⟩, hσ⟩ := @exists_smul_eq _ _ _ htr_all i j
    have hgij : Subgroup.coordPermHom e g i = j := by simpa [← hg] using hσ
    obtain ⟨b, hb⟩ := @exists_smul_eq _ _ _ hReg.isPretransitive (g • ω₀) ω₀
    change b.1 • (g • ω₀) = ω₀ at hb
    let p : P := ⟨b.1 * g, by simpa [P, mem_stabilizer_iff, mul_smul] using hb⟩
    refine ⟨⟨act p, ⟨p, rfl⟩⟩, ?_⟩
    change Subgroup.coordPermHom e (b.1 * g) i = j
    rw [map_mul, Subgroup.coordPermHom_eq_one_of_mem e b.2, one_mul, hgij]⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let Q : Subgroup P :=
    { carrier := {p : P | act p i₀ = i₀}
      one_mem' := by simp
      mul_mem' := fun {p₁ p₂} h₁ h₂ ↦ by
        change act (p₁ * p₂) i₀ = i₀
        rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
        exact (congrArg (act p₁) h₂).trans h₁
      inv_mem' := fun {p} hp ↦ by
        change act p⁻¹ i₀ = i₀
        rw [map_inv]
        exact (Equiv.Perm.inv_def (act p)).symm ▸ (Equiv.symm_apply_eq (act p)).mpr hp.symm }
  let φ : Q →* MulAut T :=
    { toFun := fun q ↦ Subgroup.coordConjAut e q.1.1 i₀
      map_one' := by
        change MulAut.coordAut (Subgroup.conjFinPiHom e 1) i₀ = 1
        rw [map_one, MulAut.coordAut_one]
      map_mul' := fun q₁ q₂ ↦ by
        change MulAut.coordAut (Subgroup.conjFinPiHom e (q₁.1.1 * q₂.1.1)) i₀ =
          MulAut.coordAut (Subgroup.conjFinPiHom e q₁.1.1) i₀ *
            MulAut.coordAut (Subgroup.conjFinPiHom e q₂.1.1) i₀
        rw [map_mul, MulAut.coordAut_mul]
        have hq₂ : MulAut.coordPermHom (Subgroup.conjFinPiHom e q₂.1.1) i₀ = i₀ := q₂.2
        rw [hq₂] }
  have hΨ_mem : ∀ b : Subgroup.socle G,
      (fun p : P ↦ e ⟨p.1⁻¹ * b.1 * p.1, by
        simpa using Subgroup.instNormalSocle.conj_mem b.1 b.2 p.1⁻¹⟩ i₀) ∈ twistedWreathBase φ := by
    intro b p q
    let c : Subgroup.socle G := ⟨p.1⁻¹ * b.1 * p.1, by
      simpa using Subgroup.instNormalSocle.conj_mem b.1 b.2 p.1⁻¹⟩
    have hq_inv : Subgroup.coordPermHom e q.1.1⁻¹ i₀ = i₀ := by
      have h : act q.1⁻¹ i₀ = i₀ := Q.inv_mem q.2
      exact h
    have hconj := Subgroup.coordPermHom_conj_apply e q.1.1⁻¹ c i₀
    rw [hq_inv] at hconj
    have hφ_inv : Subgroup.coordConjAut e q.1.1⁻¹ i₀ = (φ q)⁻¹ := by
      change φ q⁻¹ = (φ q)⁻¹; exact map_inv φ q
    rw [hφ_inv] at hconj
    have heq : (⟨(p * q.1).1⁻¹ * b.1 * (p * q.1).1, by
        simpa using Subgroup.instNormalSocle.conj_mem b.1 b.2 (p * q.1).1⁻¹⟩ : Subgroup.socle G) =
        ⟨q.1.1⁻¹ * c.1 * (q.1.1⁻¹)⁻¹,
          Subgroup.instNormalSocle.conj_mem c.1 c.2 q.1.1⁻¹⟩ := Subtype.ext (by
      simp only [Subgroup.coe_mul, mul_inv_rev, inv_inv, c, mul_assoc])
    change e ⟨(p * q.1).1⁻¹ * b.1 * (p * q.1).1, _⟩ i₀ = (φ q)⁻¹ (e c i₀)
    rw [heq]
    exact hconj
  let ΨBHom : Subgroup.socle G →* twistedWreathBase φ :=
    { toFun := fun b ↦ ⟨fun p ↦ e ⟨p.1⁻¹ * b.1 * p.1, by
        simpa using Subgroup.instNormalSocle.conj_mem b.1 b.2 p.1⁻¹⟩ i₀, hΨ_mem b⟩
      map_one' := Subtype.ext (funext fun p ↦ by
        have h1 : (⟨p.1⁻¹ * 1 * p.1, by simp⟩ : Subgroup.socle G) = 1 := Subtype.ext (by simp)
        change e ⟨p.1⁻¹ * 1 * p.1, _⟩ i₀ = 1
        rw [h1, map_one]; rfl)
      map_mul' := fun b₁ b₂ ↦ Subtype.ext (funext fun p ↦ by
        have hm : (⟨p.1⁻¹ * (b₁.1 * b₂.1) * p.1, by
          simpa using Subgroup.instNormalSocle.conj_mem (b₁ * b₂).1 (b₁ * b₂).2 p.1⁻¹⟩ :
            Subgroup.socle G) =
          ⟨p.1⁻¹ * b₁.1 * p.1, by
            simpa using Subgroup.instNormalSocle.conj_mem b₁.1 b₁.2 p.1⁻¹⟩ *
          ⟨p.1⁻¹ * b₂.1 * p.1, by
            simpa using Subgroup.instNormalSocle.conj_mem b₂.1 b₂.2 p.1⁻¹⟩ :=
          Subtype.ext (by simp [mul_assoc])
        change e ⟨p.1⁻¹ * (b₁.1 * b₂.1) * p.1, _⟩ i₀ =
          e ⟨p.1⁻¹ * b₁.1 * p.1, _⟩ i₀ * e ⟨p.1⁻¹ * b₂.1 * p.1, _⟩ i₀
        rw [hm, map_mul]; rfl) }
  have hΨB_bij : Function.Bijective ΨBHom := by
    constructor
    · intro b₁ b₂ hEq
      apply e.injective
      funext j
      obtain ⟨⟨σ, p, hp⟩, hσ⟩ := @exists_smul_eq _ _ _ htr_act i₀ j
      have hpj : Subgroup.coordPermHom e p.1 i₀ = j := by
        change act p i₀ = j; simpa [← hp] using hσ
      have hpinv : Subgroup.coordPermHom e p.1⁻¹ j = i₀ := by
        rw [map_inv]
        exact (Equiv.Perm.inv_def _).symm ▸ (Equiv.symm_apply_eq _).mpr hpj.symm
      have h1 := Subgroup.coordPermHom_conj_apply e p.1⁻¹ b₁ j
      have h2 := Subgroup.coordPermHom_conj_apply e p.1⁻¹ b₂ j
      rw [hpinv] at h1 h2
      have hval : (ΨBHom b₁).1 p = (ΨBHom b₂).1 p := congrFun (congrArg Subtype.val hEq) p
      have h1' : (ΨBHom b₁).1 p = Subgroup.coordConjAut e p.1⁻¹ j (e b₁ j) := by
        simpa [ΨBHom, inv_inv] using h1
      have h2' : (ΨBHom b₂).1 p = Subgroup.coordConjAut e p.1⁻¹ j (e b₂ j) := by
        simpa [ΨBHom, inv_inv] using h2
      exact (Subgroup.coordConjAut e p.1⁻¹ j).injective (h1'.symm.trans (hval.trans h2'))
    · intro f
      have hrep : ∀ j : Fin k, ∃ p : P, act p i₀ = j := fun j ↦ by
        obtain ⟨⟨σ, p, hp⟩, hσ⟩ := @exists_smul_eq _ _ _ htr_act i₀ j
        exact ⟨p, by simpa [← hp] using hσ⟩
      let rep : Fin k → P := fun j ↦ (hrep j).choose
      have hrep_spec : ∀ j : Fin k, act (rep j) i₀ = j := fun j ↦ (hrep j).choose_spec
      let b : Subgroup.socle G :=
        e.symm (fun j ↦ (Subgroup.coordConjAut e (rep j).1⁻¹ j).symm (f.1 (rep j)))
      refine ⟨b, Subtype.ext (funext fun p ↦ ?_)⟩
      let j : Fin k := act p i₀
      let q : Q := ⟨(rep j)⁻¹ * p, by
        change act ((rep j)⁻¹ * p) i₀ = i₀
        rw [map_mul, map_inv, Equiv.Perm.coe_mul, Function.comp_apply]
        change (act (rep j))⁻¹ j = i₀
        exact (Equiv.Perm.inv_def _).symm ▸ (Equiv.symm_apply_eq _).mpr (hrep_spec j).symm⟩
      have hpq : p = rep j * q.1 := by simp [q]
      have h1 := (ΨBHom b).2 (rep j) q
      have h2 := f.2 (rep j) q
      rw [hpq, h1, h2]
      congr 1
      have hrinv : Subgroup.coordPermHom e (rep j).1⁻¹ j = i₀ := by
        rw [map_inv]
        exact (Equiv.Perm.inv_def _).symm ▸ (Equiv.symm_apply_eq _).mpr (hrep_spec j).symm
      have hc := Subgroup.coordPermHom_conj_apply e (rep j).1⁻¹ b j
      rw [hrinv] at hc
      simpa [ΨBHom, b, inv_inv] using hc
  let ΨB : Subgroup.socle G ≃* twistedWreathBase φ := MulEquiv.ofBijective ΨBHom hΨB_bij
  have hΨB_conj : ∀ (x : P) (b : Subgroup.socle G),
      ΨB ⟨x.1 * b.1 * x.1⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 x.1⟩ =
        twistedWreathConj φ x (ΨB b) := fun x b ↦ Subtype.ext (funext fun p ↦
    congrArg (fun z ↦ e z i₀) (Subtype.ext (by simp [mul_assoc])))
  let eSD := hReg.semidirectProductStabilizerMulEquiv ω₀
  let eMap : (Subgroup.socle G ⋊[((Subgroup.socle G).normalizerMonoidHom).comp
      (Subgroup.inclusion ((Subgroup.socle G).normalizer_eq_top ▸ le_top))] P) ≃*
      TwistedWreathProduct φ :=
    { toFun := fun x ↦ ⟨ΨB x.left, x.right⟩
      invFun := fun y ↦ ⟨ΨB.symm y.left, y.right⟩
      left_inv := fun x ↦ SemidirectProduct.ext (ΨB.symm_apply_apply x.left) rfl
      right_inv := fun y ↦ SemidirectProduct.ext (ΨB.apply_symm_apply y.left) rfl
      map_mul' := fun x₁ x₂ ↦ SemidirectProduct.ext (by
        simp only [SemidirectProduct.mul_left, map_mul]
        congr 1
        exact hΨB_conj x₁.right x₂.left) rfl }
  let eG : G ≃* TwistedWreathProduct φ := eSD.symm.trans eMap
  let eΩ : Ω ≃ twistedWreathBase φ := (hReg.orbitEquiv ω₀).symm.trans ΨB.toEquiv
  have heΩ_smul : ∀ b : Subgroup.socle G, eΩ (b.1 • ω₀) = ΨB b := fun b ↦ by
    change ΨB ((hReg.orbitEquiv ω₀).symm ((hReg.orbitEquiv ω₀) b)) = ΨB b
    rw [(hReg.orbitEquiv ω₀).symm_apply_apply b]
  have hinter : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω := fun g ω ↦ by
    obtain ⟨c, rfl⟩ := @exists_smul_eq _ _ _ hReg.isPretransitive ω₀ ω
    obtain ⟨x, rfl⟩ := eSD.surjective g
    have hx_val : eSD x = x.left.1 * x.right.1 := rfl
    change eΩ (eSD x • (c.1 • ω₀)) = eG (eSD x) • eΩ (c.1 • ω₀)
    have heq : (eSD x) • (c.1 • ω₀) =
        (x.left * ⟨x.right.1 * c.1 * x.right.1⁻¹,
          Subgroup.instNormalSocle.conj_mem c.1 c.2 x.right.1⟩).1 • ω₀ := by
      have hfix : x.right.1 • ω₀ = ω₀ := x.right.2
      rw [hx_val]
      change (x.left.1 * x.right.1) • (c.1 • ω₀) =
        (x.left.1 * (x.right.1 * c.1 * x.right.1⁻¹)) • ω₀
      simp only [mul_smul, inv_smul_eq_iff.mpr hfix.symm]
    rw [heq, heΩ_smul, map_mul, hΨB_conj x.right c, heΩ_smul c]
    change ΨB x.left * twistedWreathConj φ x.right (ΨB c) =
      (eMap (eSD.symm (eSD x))) • (ΨB c)
    rw [eSD.symm_apply_apply]
    rfl
  exact ⟨P, act, htr_act, i₀, Q, φ, eG, eΩ, fun _ ↦ Iff.rfl, hinter⟩

end TwistedWreathRealization

/-! ### 8. Uniqueness and socle-structure separation helpers -/

section SeparationHelpers

/-- For an almost simple group $G$, $\mathrm{Soc}(G)$ is minimal normal in $G$. -/
theorem _root_.Subgroup.isMinimalNormal_socle_of_isAlmostSimple {G : Type*} [Group G]
    [hAS : Group.IsAlmostSimple G] : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) := by
  have hSoc := Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp hAS
  have hS := hSoc.isNonabelianSimple
  have : (Subgroup.socle G).Normal := hSoc.normal
  refine ⟨hSoc.normal, fun hbot ↦ ?_, fun K hK hKle ↦ ?_⟩
  · have : Nontrivial (Subgroup.socle G) := hS.toIsSimpleGroup.toNontrivial
    exact not_subsingleton (Subgroup.socle G) (by rw [hbot]; infer_instance)
  · have : (K.subgroupOf (Subgroup.socle G)).Normal := Subgroup.normal_subgroupOf
    rcases hS.toIsSimpleGroup.eq_bot_or_eq_top_of_normal
        (K.subgroupOf (Subgroup.socle G)) with hbot | htop
    · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
      have hm : (⟨x, hKle hx⟩ : Subgroup.socle G) ∈ K.subgroupOf (Subgroup.socle G) := hx
      rw [hbot, Subgroup.mem_bot] at hm
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hm)
    · refine Or.inr (le_antisymm hKle fun x hx ↦ ?_)
      have hm : (⟨x, hx⟩ : Subgroup.socle G) ∈ K.subgroupOf (Subgroup.socle G) :=
        htop.symm ▸ Subgroup.mem_top _
      exact hm

/-- In a simple diagonal action, every minimal normal subgroup of $\mathrm{Soc}(G)$ meets every
point stabilizer trivially. -/
theorem eq_one_of_mem_minimalNormal_of_fullDiagonal {G Ω T : Type*} [Group G] [MulAction G Ω]
    [Group T] [Group.IsNonabelianSimple T] {k : ℕ} (hk : 2 ≤ k)
    (e : Subgroup.socle G ≃* (Fin k → T)) (ω : Ω) (α : Fin k → MulAut T)
    (hdiag : ∀ b : Subgroup.socle G, b.1 ∈ stabilizer G ω ↔ ∃ t : T, ∀ i : Fin k, e b i = α i t)
    {L : Subgroup (Subgroup.socle G)} (hL : PaperLib.Subgroup.IsMinimalNormal L)
    {x : Subgroup.socle G}
    (hxL : x ∈ L) (hxStab : x.1 ∈ stabilizer G ω) : x = 1 := by
  obtain ⟨i₀, hi₀⟩ := Subgroup.eq_coordFactor_of_isMinimalNormal_finPi (hL.map_mulEquiv e)
  have hmem : e x ∈ (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i₀).range :=
    hi₀ ▸ Subgroup.mem_map_of_mem (e : Subgroup.socle G →* (Fin k → T)) hxL
  obtain ⟨u, hu⟩ := hmem
  obtain ⟨t, ht⟩ := (hdiag x).mp hxStab
  have : Nontrivial (Fin k) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  obtain ⟨j, hj⟩ := exists_ne i₀
  have htj : α j t = 1 := by
    rw [← ht j, ← hu]; simp [hj]
  have ht1 : t = 1 := (α j).injective (by simpa [map_one] using htj)
  apply e.injective
  funext i
  rw [ht i, ht1, map_one, map_one]; rfl

/-- In a base-socle-compatible wreath embedding over a simple diagonal component $H$, every minimal
normal subgroup of $\mathrm{Soc}(G)$ meets every point stabilizer trivially. -/
theorem eq_one_of_mem_minimalNormal_of_wreath_fullDiagonal {G Ω T : Type*} [Group G]
    [MulAction G Ω] [Group T] {m ℓ d : ℕ} {H : Subgroup (Equiv.Perm (Fin d))}
    {G' : Subgroup (TauCeti.WreathProduct H (Fin m))} (hℓ : 2 ≤ ℓ)
    [Group.IsNonabelianSimple T] (eG : G ≃* G') (eΩ : Ω ≃ (Fin m → Fin d))
    (hinter : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω)
    (hbase : ∀ g : G, g ∈ Subgroup.socle G ↔
      (eG g).1.right = 1 ∧ ∀ i : Fin m, (eG g).1.left i ∈ Subgroup.socle H)
    (eSocG : Subgroup.socle G ≃* (Fin (m * ℓ) → T))
    (eSocH : Subgroup.socle H ≃* (Fin ℓ → T))
    (hHdiag : ∀ x : Fin d, ∃ α : Fin ℓ → MulAut T, ∀ b : Subgroup.socle H,
      b.1 ∈ stabilizer H x ↔ ∃ t : T, ∀ j : Fin ℓ, eSocH b j = α j t)
    (ω : Ω) {L : Subgroup (Subgroup.socle G)} (hL : PaperLib.Subgroup.IsMinimalNormal L)
    {x : Subgroup.socle G}
    (hxL : x ∈ L) (hxStab : x.1 ∈ stabilizer G ω) : x = 1 := by
  let ψ : Subgroup.socle G →* (Fin m → Subgroup.socle H) :=
    { toFun := fun b i ↦ ⟨(eG b.1).1.left i, ((hbase b.1).mp b.2).2 i⟩
      map_one' := funext fun i ↦ Subtype.ext (by simp)
      map_mul' := fun b₁ b₂ ↦ funext fun i ↦ Subtype.ext <| by
        have hr : (eG b₁.1).1.right = 1 := ((hbase b₁.1).mp b₁.2).1
        simp [map_mul, TauCeti.PermutationWreathProduct.mul_left, hr] }
  have hψ_inj : Function.Injective ψ := fun b₁ b₂ hEq ↦ Subtype.ext <| eG.injective <|
    Subtype.ext <| SemidirectProduct.ext
      (funext fun i ↦ congrArg Subtype.val (congrFun hEq i))
      (((hbase b₁.1).mp b₁.2).1.trans ((hbase b₂.1).mp b₂.2).1.symm)
  have hcard : Nat.card (Subgroup.socle G) = Nat.card (Fin m → Subgroup.socle H) := by
    rw [Nat.card_congr eSocG.toEquiv, Nat.card_fun, Nat.card_fin,
      Nat.card_fun, Nat.card_fin, Nat.card_congr eSocH.toEquiv, Nat.card_fun, Nat.card_fin,
      ← pow_mul, mul_comm]
  have hψ_bij : Function.Bijective ψ :=
    (Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard⟩
  let eψ : Subgroup.socle G ≃* (Fin m → Subgroup.socle H) := MulEquiv.ofBijective ψ hψ_bij
  let eFlat : (Fin m → Fin ℓ → T) ≃* (Fin (m * ℓ) → T) :=
    { toFun := fun f idx ↦ f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      invFun := fun g i j ↦ g (finProdFinEquiv (i, j))
      left_inv := fun f ↦ funext fun i ↦ funext fun j ↦ by simp
      right_inv := fun g ↦ funext fun idx ↦ congrArg g (finProdFinEquiv.apply_symm_apply idx)
      map_mul' := fun _ _ ↦ rfl }
  let eAll : Subgroup.socle G ≃* (Fin (m * ℓ) → T) :=
    (eψ.trans (MulEquiv.piCongrRight fun _ ↦ eSocH)).trans eFlat
  obtain ⟨idx, hidx⟩ := Subgroup.eq_coordFactor_of_isMinimalNormal_finPi (hL.map_mulEquiv eAll)
  have hx_mem : eAll x ∈ (MonoidHom.mulSingle (fun _ : Fin (m * ℓ) ↦ T) idx).range :=
    hidx ▸ Subgroup.mem_map_of_mem (eAll : Subgroup.socle G →* (Fin (m * ℓ) → T)) hxL
  obtain ⟨u, hu⟩ := hx_mem
  let i₀ : Fin m := (finProdFinEquiv.symm idx).1
  let j₀ : Fin ℓ := (finProdFinEquiv.symm idx).2
  have hidx_eq : finProdFinEquiv (i₀, j₀) = idx := finProdFinEquiv.apply_symm_apply idx
  have hψx_stab : (ψ x i₀).1 ∈ stabilizer H (eΩ ω i₀) := by
    rw [mem_stabilizer_iff]
    have hfix : (eG x.1 • eΩ ω) i₀ = eΩ ω i₀ := by
      rw [← hinter x.1 ω, show x.1 • ω = ω from hxStab]
    have hr : (eG x.1).1.right = 1 := ((hbase x.1).mp x.2).1
    change (eG x.1).1.left i₀ • eΩ ω ((eG x.1).1.right⁻¹ i₀) = eΩ ω i₀ at hfix
    change (eG x.1).1.left i₀ • eΩ ω i₀ = eΩ ω i₀
    simpa [hr] using hfix
  obtain ⟨α, hα⟩ := hHdiag (eΩ ω i₀)
  obtain ⟨t, ht⟩ := (hα (ψ x i₀)).mp hψx_stab
  have : Nontrivial (Fin ℓ) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  obtain ⟨j₁, hj₁⟩ := exists_ne j₀
  have hne_idx : finProdFinEquiv (i₀, j₁) ≠ idx := fun hEq ↦ hj₁ <| by
    have := congrArg Prod.snd (finProdFinEquiv.injective (hEq.trans hidx_eq.symm))
    exact this
  have htj₁ : α j₁ t = 1 := by
    have h1 := congrFun hu (finProdFinEquiv (i₀, j₁))
    have h2 : eAll x (finProdFinEquiv (i₀, j₁)) = eSocH (ψ x i₀) j₁ := by
      change eSocH (ψ x (finProdFinEquiv.symm (finProdFinEquiv (i₀, j₁))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (i₀, j₁))).2 = _
      rw [finProdFinEquiv.symm_apply_apply]
    rw [h2, ht j₁] at h1
    simpa [hne_idx] using h1.symm
  have ht1 : t = 1 := (α j₁).injective (by simpa [map_one] using htj₁)
  have hu1 : u = 1 := by
    have h1 := congrFun hu idx
    have h2 : eAll x idx = eSocH (ψ x i₀) j₀ := rfl
    rw [h2, ht j₀, ht1, map_one] at h1
    simpa using h1
  apply eAll.injective
  rw [← hu, hu1, map_one, map_one]

/-- In a base-socle-compatible wreath embedding with non-regular socle $\mathrm{Soc}(G) \simeq^*
T^k$ ($T$ nonabelian simple), there exists a minimal normal subgroup of $\mathrm{Soc}(G)$ meeting
some point stabilizer nontrivially. -/
theorem exists_ne_one_mem_minimalNormal_of_wreath_nonregular {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω] {k d : ℕ}
    {T : Subgroup G} {H : Subgroup (Equiv.Perm (Fin d))}
    {G' : Subgroup (TauCeti.WreathProduct H (Fin k))}
    [Group.IsNonabelianSimple T] (hNotReg : ¬ IsRegular (Subgroup.socle G) Ω)
    (eG : G ≃* G') (eΩ : Ω ≃ (Fin k → Fin d))
    (hinter : ∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω)
    (hbase : ∀ g : G, g ∈ Subgroup.socle G ↔
      (eG g).1.right = 1 ∧ ∀ i : Fin k, (eG g).1.left i ∈ Subgroup.socle H)
    (eSocG : Subgroup.socle G ≃* (Fin k → T)) (eSocH : Subgroup.socle H ≃* T) :
    ∃ (ω : Ω) (L : Subgroup (Subgroup.socle G)) (x : Subgroup.socle G),
      PaperLib.Subgroup.IsMinimalNormal L ∧ x ∈ L ∧ x.1 ∈ stabilizer G ω ∧ x ≠ 1 := by
  have hSocNe : Subgroup.socle G ≠ ⊥ := socle_ne_bot_of_isQuasiPreprimitive Ω
  have hSocTr : IsPretransitive (Subgroup.socle G) Ω :=
    ((isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G Ω).mp inferInstance).2
      (Subgroup.socle G) inferInstance hSocNe
  have hNotSemi : ¬ IsSemiregular (Subgroup.socle G) Ω := fun hSemi ↦
    hNotReg ⟨inferInstance, hSocTr, hSemi⟩
  rw [isSemiregular_iff_eq_one_of_smul_eq] at hNotSemi
  push Not at hNotSemi
  obtain ⟨b, ω, hbω, hb1⟩ := hNotSemi
  let ψ : Subgroup.socle G →* (Fin k → Subgroup.socle H) :=
    { toFun := fun c i ↦ ⟨(eG c.1).1.left i, ((hbase c.1).mp c.2).2 i⟩
      map_one' := funext fun i ↦ Subtype.ext (by simp)
      map_mul' := fun c₁ c₂ ↦ funext fun i ↦ Subtype.ext <| by
        have hr : (eG c₁.1).1.right = 1 := ((hbase c₁.1).mp c₁.2).1
        simp [map_mul, TauCeti.PermutationWreathProduct.mul_left, hr] }
  have hψ_inj : Function.Injective ψ := fun c₁ c₂ hEq ↦ Subtype.ext <| eG.injective <|
    Subtype.ext <| SemidirectProduct.ext
      (funext fun i ↦ congrArg Subtype.val (congrFun hEq i))
      (((hbase c₁.1).mp c₁.2).1.trans ((hbase c₂.1).mp c₂.2).1.symm)
  have hcard : Nat.card (Subgroup.socle G) = Nat.card (Fin k → Subgroup.socle H) := by
    rw [Nat.card_congr eSocG.toEquiv, Nat.card_fun, Nat.card_fin,
      Nat.card_fun, Nat.card_fin, Nat.card_congr eSocH.toEquiv]
  let eψ : Subgroup.socle G ≃* (Fin k → Subgroup.socle H) :=
    MulEquiv.ofBijective ψ ((Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard⟩)
  have hex : ∃ i₀ : Fin k, ψ b i₀ ≠ 1 := by
    by_contra hall; push Not at hall
    exact hb1 (hψ_inj (by rw [map_one]; exact funext hall))
  obtain ⟨i₀, hi₀⟩ := hex
  have : IsSimpleGroup (Subgroup.socle H) := eSocH.isSimpleGroup
  have : Group.IsNonabelianSimple (Subgroup.socle H) :=
    ⟨fun hComm ↦ Group.IsNonabelianSimple.not_isMulCommutative (G := T)
      (.of_comm fun a b ↦ eSocH.symm.injective (by rw [map_mul, map_mul, mul_comm']))⟩
  let L' : Subgroup (Fin k → Subgroup.socle H) :=
    (MonoidHom.mulSingle (fun _ : Fin k ↦ Subgroup.socle H) i₀).range
  let L : Subgroup (Subgroup.socle G) := L'.map eψ.symm.toMonoidHom
  have hL : PaperLib.Subgroup.IsMinimalNormal L :=
    (Subgroup.coordFactor_isMinimalNormal i₀).map_mulEquiv eψ.symm
  let x : Subgroup.socle G := eψ.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ Subgroup.socle H) i₀
    (ψ b i₀))
  have hxL : x ∈ L := ⟨MonoidHom.mulSingle _ i₀ (ψ b i₀), ⟨ψ b i₀, rfl⟩, rfl⟩
  have hx1 : x ≠ 1 := fun h1 ↦ hi₀ <| by
    have := congrFun (congrArg eψ h1) i₀
    simpa [x] using this
  have hx_stab : x.1 ∈ stabilizer G ω := by
    rw [mem_stabilizer_iff]
    apply eΩ.injective
    rw [hinter x.1 ω]
    funext i
    have hrx : (eG x.1).1.right = 1 := ((hbase x.1).mp x.2).1
    have hrb : (eG b.1).1.right = 1 := ((hbase b.1).mp b.2).1
    have hψx : ψ x = MonoidHom.mulSingle (fun _ : Fin k ↦ Subgroup.socle H) i₀ (ψ b i₀) :=
      eψ.apply_symm_apply _
    have hleft_x : (eG x.1).1.left i = (ψ x i).1 := rfl
    change (eG x.1).1.left i • eΩ ω ((eG x.1).1.right⁻¹ i) = eΩ ω i
    rw [hrx, inv_one, Equiv.Perm.coe_one, id_eq, hleft_x, hψx]
    by_cases hii : i = i₀
    · rw [hii]
      simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
      change b.1 • ω = ω at hbω
      have hfix := congrFun (congrArg eΩ hbω) i₀
      rw [hinter b.1 ω] at hfix
      change (eG b.1).1.left i₀ • eΩ ω ((eG b.1).1.right⁻¹ i₀) = eΩ ω i₀ at hfix
      change (eG b.1).1.left i₀ • eΩ ω i₀ = eΩ ω i₀
      simpa [hrb] using hfix
    · simp [hii]
  exact ⟨ω, L, x, hL, hxL, hx_stab, hx1⟩

end SeparationHelpers

end MulAction
