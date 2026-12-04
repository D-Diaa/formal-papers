module

public import PaperLib.Algebra.ClusterScattering.RelativeProjective

/-!
# Support Tilting Pairs, `g`-Vectors, and Bongartz Complements

This module develops the homological theory of support tilting tuples and Bongartz complements for
representations of an acyclic $d$-skew-symmetrizable species $(B_0, d)$.

## Main declarations

- `TauCeti.SpeciesRep.dimVecToGVec`, `TauCeti.SpeciesRep.sum_dimVecToGVec_mul_d_eq_eulerOp`,
  `TauCeti.SpeciesRep.dimVecToGVec_projRep`: the linear $g$-vector map, its Euler-form pairing
  identity, and standard-basis evaluation on indecomposable projectives.
- `TauCeti.SpeciesRep.InSubcat`, `TauCeti.SpeciesRep.InAdd`, `TauCeti.SpeciesRep.relProjSum`,
  `TauCeti.SpeciesRep.inAdd_piRep_indec_iff`, `TauCeti.SpeciesRep.relProj_inAdd_relProjSum`:
  vanishing subcategories $\mathcal{C}_Q$, additive closures $\mathrm{add}(U)$, and the
  characterization of relative projectives inside $\mathcal{C}_Q$.
- `TauCeti.SpeciesRep.SupportTilt`, `TauCeti.SpeciesRep.SupportTilt.gVec`,
  `TauCeti.SpeciesRep.SupportTilt.init`, `TauCeti.SpeciesRep.SupportTilt.restQ`,
  `TauCeti.SpeciesRep.SupportTilt.restRep`,
  `TauCeti.SpeciesRep.SupportTilt.rigid_complement_iso_of_mutual`,
  `TauCeti.SpeciesRep.SupportTilt.rigid_shift_unique`: support tilting $n$-tuples, their
  $g$-vectors, initial projective tuple, and complement uniqueness bounds.
- `TauCeti.SpeciesRep.SupportTilt.BongartzExt`,
  `TauCeti.SpeciesRep.SupportTilt.exists_bongartzExt`,
  `TauCeti.SpeciesRep.SupportTilt.bongartzComp`,
  `TauCeti.SpeciesRep.SupportTilt.iso_bongartzComp_of_ext1_zero`,
  `TauCeti.SpeciesRep.SupportTilt.isGreen`,
  `TauCeti.SpeciesRep.SupportTilt.bongartzComp_iso_of_agree_ne`: existence and uniqueness of the
  Bongartz complement $X_B(T, k)$ and the green/red direction predicate.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TauCeti

namespace SpeciesRep

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
variable {hB₀ : B₀.IsSkewSymmetrizer d}

/-! ### 1. The `g`-Vector Map `dimVecToGVec` -/

section GVectorMap

/-- The `g`-vector associated to an integer dimension vector `u`:
`g_j(u) = u_j - ∑ i, (B₀ j i)⁺ * u_i`. -/
def dimVecToGVec (B₀ : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℤ) : Fin n → ℤ :=
  fun j ↦ u j - ∑ i : Fin n, (B₀ j i)⁺ * u i

/-- The `g`-vector map sends `0` to `0`. -/
theorem dimVecToGVec_zero (B₀ : Matrix (Fin n) (Fin n) ℤ) :
    dimVecToGVec B₀ 0 = 0 := by
  funext j; simp [dimVecToGVec]

/-- The `g`-vector map is additive. -/
theorem dimVecToGVec_add (B₀ : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) :
    dimVecToGVec B₀ (u + v) = dimVecToGVec B₀ u + dimVecToGVec B₀ v := by
  funext j; simp only [dimVecToGVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- The `g`-vector map respects negation. -/
theorem dimVecToGVec_neg (B₀ : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℤ) :
    dimVecToGVec B₀ (-u) = -dimVecToGVec B₀ u := by
  funext j; simp only [dimVecToGVec, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring

/-- The `g`-vector map respects subtraction. -/
theorem dimVecToGVec_sub (B₀ : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) :
    dimVecToGVec B₀ (u - v) = dimVecToGVec B₀ u - dimVecToGVec B₀ v := by
  rw [sub_eq_add_neg, dimVecToGVec_add, dimVecToGVec_neg, ← sub_eq_add_neg]

/-- The `g`-vector map is `ℤ`-homogeneous. -/
theorem dimVecToGVec_smul (B₀ : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) (u : Fin n → ℤ) :
    dimVecToGVec B₀ (c • u) = c • dimVecToGVec B₀ u := by
  funext j; simp only [dimVecToGVec, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The `g`-vector map commutes with finite sums. -/
theorem dimVecToGVec_sum {ι : Type*} (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (S : Finset ι) (u : ι → Fin n → ℤ) :
    dimVecToGVec B₀ (∑ a ∈ S, u a) = ∑ a ∈ S, dimVecToGVec B₀ (u a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dimVecToGVec_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, dimVecToGVec_add, ih, Finset.sum_insert ha]

/-- Exact Euler-form pairing identity:
`∑ j, dimVecToGVec B₀ u j * d j * v j = eulerOp B₀ d u v`. -/
theorem sum_dimVecToGVec_mul_d_eq_eulerOp (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (d u v : Fin n → ℤ) :
    ∑ j : Fin n, dimVecToGVec B₀ u j * d j * v j = eulerOp B₀ d u v := by
  unfold dimVecToGVec; rw [eulerOp_def]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The `g`-vector of the indecomposable projective `projRep v` is the standard basis vector
`Pi.single v 1`. -/
theorem dimVecToGVec_projRep (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : Fin n) :
    dimVecToGVec B₀ (projRep hB₀ hacyc v).dimVec = Pi.single v (1 : ℤ) := by
  funext j
  have h1 := sum_dimVecToGVec_mul_d_eq_eulerOp B₀ d (projRep hB₀ hacyc v).dimVec
    (simpleRep hB₀ j).dimVec
  have h2 := eulerOp_projRep hB₀ hacyc v (simpleRep hB₀ j)
  rw [dimVec_simpleRep] at h1 h2
  have hlhs : ∑ t : Fin n, dimVecToGVec B₀ (projRep hB₀ hacyc v).dimVec t * d t *
      (Pi.single j (1 : ℤ) : Fin n → ℤ) t =
      dimVecToGVec B₀ (projRep hB₀ hacyc v).dimVec j * d j := by
    rw [Finset.sum_eq_single j (fun t _ htj ↦ by simp [Pi.single_eq_of_ne htj])
      (fun h ↦ absurd (Finset.mem_univ j) h)]; simp
  have hmul : dimVecToGVec B₀ (projRep hB₀ hacyc v).dimVec j * d j =
      (Pi.single v (1 : ℤ) : Fin n → ℤ) j * d j := by
    rw [← hlhs, h1, h2]
    by_cases hjv : j = v
    · subst hjv; simp
    · simp [Pi.single_eq_of_ne hjv, Pi.single_eq_of_ne (Ne.symm hjv)]
  exact mul_right_cancel₀ (hB₀.1 j).ne' hmul

/-- Isomorphic representations have equal `g`-vectors. -/
theorem dimVecToGVec_of_iso {V W : SpeciesRep hB₀} (e : RepIso V W) :
    dimVecToGVec B₀ V.dimVec = dimVecToGVec B₀ W.dimVec := by
  rw [e.dimVec_eq]

/-- The `g`-vector of a direct sum `prodRep V W` is the sum of the `g`-vectors. -/
theorem dimVecToGVec_prodRep (V W : SpeciesRep hB₀) :
    dimVecToGVec B₀ (prodRep V W).dimVec =
      dimVecToGVec B₀ V.dimVec + dimVecToGVec B₀ W.dimVec := by
  rw [dimVec_prodRep, dimVecToGVec_add]

/-- The `g`-vector of a finite product `piRep F` is the sum of the component `g`-vectors. -/
theorem dimVecToGVec_piRep {ι : Type} [Fintype ι] (F : ι → SpeciesRep hB₀) :
    dimVecToGVec B₀ (piRep F).dimVec = ∑ t : ι, dimVecToGVec B₀ (F t).dimVec := by
  rw [dimVec_piRep, dimVecToGVec_sum]

/-- The `g`-vector is additive on short exact sequences. -/
theorem dimVecToGVec_shortExact {A B C : SpeciesRep hB₀} {f : RepHom A B} {g : RepHom B C}
    (hse : ShortExact f g) :
    dimVecToGVec B₀ B.dimVec = dimVecToGVec B₀ A.dimVec + dimVecToGVec B₀ C.dimVec := by
  rw [hse.dimVec_eq, dimVecToGVec_add]

end GVectorMap

/-! ### 2. Subcategories `InSubcat` and Additive Closures `InAdd` -/

section SubcatAndAdd

/-- Full subcategory $\mathcal{C}_Q$ of representations vanishing on `Q : Finset (Fin n)`. -/
def InSubcat (Q : Finset (Fin n)) (V : SpeciesRep hB₀) : Prop :=
  ∀ q ∈ Q, Subsingleton (V.space q)

/-- The zero representation lies in `InSubcat Q`. -/
theorem inSubcat_zero (Q : Finset (Fin n)) : InSubcat Q (zeroRep hB₀) :=
  fun q _ ↦ (totalDim_eq_zero_iff (zeroRep hB₀)).mp totalDim_zeroRep q

/-- Membership in `InSubcat Q` is preserved under representation isomorphisms. -/
theorem inSubcat_of_iso {Q : Finset (Fin n)} {V W : SpeciesRep hB₀} (e : RepIso V W)
    (hV : InSubcat Q V) : InSubcat Q W := fun q hq ↦
  (e.toLinearEquiv q).toEquiv.subsingleton_congr.mp (hV q hq)

/-- `InSubcat Q` is closed under binary direct sums. -/
theorem inSubcat_prodRep {Q : Finset (Fin n)} {V W : SpeciesRep hB₀}
    (hV : InSubcat Q V) (hW : InSubcat Q W) : InSubcat Q (prodRep V W) := fun q hq ↦
  ⟨fun a b ↦ Prod.ext ((hV q hq).elim a.1 b.1) ((hW q hq).elim a.2 b.2)⟩

/-- Left direct summands inherit membership in `InSubcat Q`. -/
theorem inSubcat_prod_left {Q : Finset (Fin n)} {V W : SpeciesRep hB₀}
    (h : InSubcat Q (prodRep V W)) : InSubcat Q V := fun q hq ↦
  ⟨fun a b ↦ (Prod.mk.inj ((h q hq).elim (a, 0) (b, 0))).1⟩

/-- Right direct summands inherit membership in `InSubcat Q`. -/
theorem inSubcat_prod_right {Q : Finset (Fin n)} {V W : SpeciesRep hB₀}
    (h : InSubcat Q (prodRep V W)) : InSubcat Q W := fun q hq ↦
  ⟨fun a b ↦ (Prod.mk.inj ((h q hq).elim (0, a) (0, b))).2⟩

/-- `InSubcat Q` is closed under finite products `piRep`. -/
theorem inSubcat_piRep {Q : Finset (Fin n)} {ι : Type} [Fintype ι] {F : ι → SpeciesRep hB₀}
    (hF : ∀ t, InSubcat Q (F t)) : InSubcat Q (piRep F) := fun q hq ↦
  @Pi.instSubsingleton _ _ (fun t ↦ hF t q hq)

/-- Subobjects of representations in `InSubcat Q` lie in `InSubcat Q`. -/
theorem inSubcat_of_mono {Q : Finset (Fin n)} {V W : SpeciesRep hB₀} {f : RepHom V W}
    (hf : f.IsMono) (hW : InSubcat Q W) : InSubcat Q V := fun q hq ↦
  ⟨fun _ _ ↦ hf q ((hW q hq).elim _ _)⟩

/-- Quotients of representations in `InSubcat Q` lie in `InSubcat Q`. -/
theorem inSubcat_of_epi {Q : Finset (Fin n)} {V W : SpeciesRep hB₀} {f : RepHom V W}
    (hf : f.IsEpi) (hV : InSubcat Q V) : InSubcat Q W := fun q hq ↦
  ⟨fun a b ↦ by
    rcases hf q a with ⟨x, rfl⟩; rcases hf q b with ⟨y, rfl⟩; rw [(hV q hq).elim x y]⟩

/-- `InSubcat Q` is closed under extensions. -/
theorem inSubcat_shortExact_mid {Q : Finset (Fin n)} {A B C : SpeciesRep hB₀}
    {f : RepHom A B} {g : RepHom B C} (hse : ShortExact f g)
    (hA : InSubcat Q A) (hC : InSubcat Q C) : InSubcat Q B := fun q hq ↦
  ⟨fun b₁ b₂ ↦ by
    have hker : b₁ - b₂ ∈ LinearMap.ker (g.apply q) := by
      rw [LinearMap.mem_ker, map_sub, (hC q hq).elim (g.apply q b₁) (g.apply q b₂), sub_self]
    rw [← hse.exact q] at hker
    rcases hker with ⟨a, ha⟩
    rw [(hA q hq).elim a 0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm⟩

/-- Every relative projective `relProjRep Q v` lies in `InSubcat Q`. -/
theorem inSubcat_relProjRep (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) (v : Fin n) : InSubcat Q (relProjRep hB₀ hacyc Q v) :=
  fun _ hq ↦ relProjRep_vanish_on_Q hB₀ hacyc Q v hq

/-- Additive closure `add(U)`: `V` is a direct summand of a finite power `powRep U m`. -/
def InAdd (U V : SpeciesRep hB₀) : Prop :=
  ∃ (m : ℕ) (K : SpeciesRep hB₀), Nonempty (RepIso (prodRep K V) (powRep U m))

/-- Every representation belongs to its own additive closure. -/
theorem inAdd_self (U : SpeciesRep hB₀) : InAdd U U :=
  ⟨1, zeroRep hB₀, ⟨(RepIso.prodZeroLeft (zeroRep hB₀) U totalDim_zeroRep).trans
    (RepIso.piFinOne U).symm⟩⟩

/-- The zero representation lies in `InAdd U`. -/
theorem inAdd_zero (U : SpeciesRep hB₀) : InAdd U (zeroRep hB₀) :=
  ⟨0, zeroRep hB₀, ⟨RepIso.ofTotalDimZero (by simp [totalDim_prodRep, totalDim_zeroRep])
    (by simp [totalDim_piRep])⟩⟩

/-- `InAdd U` is invariant under isomorphism in its right argument. -/
theorem inAdd_of_iso {U V W : SpeciesRep hB₀} (e : RepIso V W) (hV : InAdd U V) :
    InAdd U W := by
  rcases hV with ⟨m, K, ⟨eV⟩⟩
  exact ⟨m, K, ⟨(RepIso.prodCongr (RepIso.refl K) e.symm).trans eV⟩⟩

/-- `InAdd` is invariant under isomorphism in its generating argument. -/
theorem inAdd_of_iso_left {U₁ U₂ V : SpeciesRep hB₀} (e : RepIso U₁ U₂)
    (hV : InAdd U₁ V) : InAdd U₂ V := by
  rcases hV with ⟨m, K, ⟨eV⟩⟩
  let ep : RepIso (powRep U₁ m) (powRep U₂ m) :=
    RepIso.ofBijective (piMk fun t ↦ e.toHom.comp (piProj _ t))
      (fun i x y h ↦ funext fun t ↦ (e.toLinearEquiv i).injective (congr_fun h t))
      (fun i y ↦ ⟨fun t ↦ (e.toLinearEquiv i).symm (y t),
        funext fun t ↦ (e.toLinearEquiv i).apply_symm_apply (y t)⟩)
  exact ⟨m, K, ⟨eV.trans ep⟩⟩

/-- `InAdd U` is closed under passing to direct summands. -/
theorem inAdd_directSummand {U V W K : SpeciesRep hB₀}
    (e : RepIso (prodRep K V) W) (hW : InAdd U W) : InAdd U V := by
  rcases hW with ⟨m, L, ⟨eW⟩⟩
  let eAssoc : RepIso (prodRep (prodRep L K) V) (prodRep L (prodRep K V)) :=
    { toHom := prodMk ((prodFst L K).comp (prodFst _ _))
        (prodMk ((prodSnd L K).comp (prodFst _ _)) (prodSnd _ _))
      invHom := prodMk (prodMk (prodFst _ _) ((prodFst K V).comp (prodSnd _ _)))
        ((prodSnd K V).comp (prodSnd _ _))
      inv_comp := by ext i p; rfl
      comp_inv := by ext i p; rfl }
  exact ⟨m, prodRep L K, ⟨eAssoc.trans ((RepIso.prodCongr (RepIso.refl L) e).trans eW)⟩⟩

/-- `InAdd U` is closed under binary direct sums. -/
theorem inAdd_prodRep {U V W : SpeciesRep hB₀} (hV : InAdd U V) (hW : InAdd U W) :
    InAdd U (prodRep V W) := by
  rcases hV with ⟨m₁, K₁, ⟨e₁⟩⟩
  rcases hW with ⟨m₂, K₂, ⟨e₂⟩⟩
  let eSwap : RepIso (prodRep (prodRep K₁ K₂) (prodRep V W))
      (prodRep (prodRep K₁ V) (prodRep K₂ W)) :=
    { toHom := prodMk (prodMk ((prodFst K₁ K₂).comp (prodFst _ _))
        ((prodFst V W).comp (prodSnd _ _)))
        (prodMk ((prodSnd K₁ K₂).comp (prodFst _ _)) ((prodSnd V W).comp (prodSnd _ _)))
      invHom := prodMk (prodMk ((prodFst K₁ V).comp (prodFst _ _))
        ((prodFst K₂ W).comp (prodSnd _ _)))
        (prodMk ((prodSnd K₁ V).comp (prodFst _ _)) ((prodSnd K₂ W).comp (prodSnd _ _)))
      inv_comp := by ext i p; rfl
      comp_inv := by ext i p; rfl }
  let toF : Fin (m₁ + m₂) → RepHom (prodRep (powRep U m₁) (powRep U m₂)) U :=
    fun t ↦ match finSumFinEquiv.symm t with
      | Sum.inl s => (piProj (fun _ : Fin m₁ ↦ U) s).comp (prodFst _ _)
      | Sum.inr s => (piProj (fun _ : Fin m₂ ↦ U) s).comp (prodSnd _ _)
  let eSum : RepIso (prodRep (powRep U m₁) (powRep U m₂)) (powRep U (m₁ + m₂)) :=
    { toHom := piMk toF
      invHom := prodMk
        (piMk fun s ↦ piProj (fun _ : Fin (m₁ + m₂) ↦ U) (finSumFinEquiv (Sum.inl s)))
        (piMk fun s ↦ piProj (fun _ : Fin (m₁ + m₂) ↦ U) (finSumFinEquiv (Sum.inr s)))
      inv_comp := by
        ext i p
        refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_)
        · change (toF (finSumFinEquiv (Sum.inl s))).apply i p = p.1 s; simp [toF]; rfl
        · change (toF (finSumFinEquiv (Sum.inr s))).apply i p = p.2 s; simp [toF]; rfl
      comp_inv := by
        ext i y; funext t
        change (toF t).apply i (fun s ↦ y (finSumFinEquiv (Sum.inl s)),
          fun s ↦ y (finSumFinEquiv (Sum.inr s))) = y t
        dsimp only [toF]
        cases ht : finSumFinEquiv.symm t with
        | inl s =>
          have heq : finSumFinEquiv (Sum.inl s) = t := by rw [← ht, Equiv.apply_symm_apply]
          change y (finSumFinEquiv (Sum.inl s)) = y t; rw [heq]
        | inr s =>
          have heq : finSumFinEquiv (Sum.inr s) = t := by rw [← ht, Equiv.apply_symm_apply]
          change y (finSumFinEquiv (Sum.inr s)) = y t; rw [heq] }
  exact ⟨m₁ + m₂, prodRep K₁ K₂, ⟨eSwap.trans ((RepIso.prodCongr e₁ e₂).trans eSum)⟩⟩

/-- `InAdd U` is closed under finite direct powers `powRep`. -/
theorem inAdd_powRep {U V : SpeciesRep hB₀} (hV : InAdd U V) :
    ∀ k : ℕ, InAdd U (powRep V k)
  | 0 => inAdd_of_iso (RepIso.ofTotalDimZero totalDim_zeroRep (by simp [totalDim_piRep]))
      (inAdd_zero U)
  | k + 1 =>
    inAdd_of_iso (RepIso.piSplitAt (fun _ : Fin (k + 1) ↦ V) 0).symm
      (inAdd_prodRep hV (inAdd_powRep hV k))

/-- `InAdd U` is closed under finite products `piRep`. -/
theorem inAdd_piRep {ι : Type} [Fintype ι] {U : SpeciesRep hB₀} {F : ι → SpeciesRep hB₀}
    (hF : ∀ t, InAdd U (F t)) : InAdd U (piRep F) := by
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  suffices hfin : ∀ (m : ℕ) (G : Fin m → SpeciesRep hB₀),
      (∀ s, InAdd U (G s)) → InAdd U (piRep G) from
    inAdd_of_iso (RepIso.piEquiv F eqv)
      (hfin (Fintype.card ι) (fun s ↦ F (eqv s)) (fun s ↦ hF (eqv s)))
  intro m
  induction m with
  | zero =>
    intro G _
    exact inAdd_of_iso (RepIso.ofTotalDimZero totalDim_zeroRep (by simp [totalDim_piRep]))
      (inAdd_zero U)
  | succ m ih =>
    intro G hG
    exact inAdd_of_iso (RepIso.piSplitAt G 0).symm
      (inAdd_prodRep (hG 0) (ih _ fun u ↦ hG _))

/-- Transitivity of additive closures: `V ∈ add(U)` and `W ∈ add(V)` imply `W ∈ add(U)`. -/
theorem inAdd_trans {U V W : SpeciesRep hB₀} (hUV : InAdd U V) (hVW : InAdd V W) :
    InAdd U W := by
  rcases hVW with ⟨m, K, ⟨e⟩⟩
  exact inAdd_directSummand e (inAdd_powRep hUV m)

/-- If `U` lies in `InSubcat Q`, then so does every object in `InAdd U`. -/
theorem inAdd_inSubcat {Q : Finset (Fin n)} {U V : SpeciesRep hB₀}
    (hU : InSubcat Q U) (hUV : InAdd U V) : InSubcat Q V := by
  rcases hUV with ⟨m, K, ⟨e⟩⟩
  exact inSubcat_prod_right (inSubcat_of_iso e.symm (inSubcat_piRep fun _ ↦ hU))

/-- `Ext1(U, W) = 0` propagates to `Ext1(V, W) = 0` for all `V ∈ add(U)`. -/
theorem inAdd_ext1_left {U V W : SpeciesRep hB₀}
    (hU : Subsingleton (RepExt1 U W)) (hUV : InAdd U V) : Subsingleton (RepExt1 V W) := by
  rcases hUV with ⟨m, K, ⟨e⟩⟩
  have hPow := (ext1PiLeft (fun _ : Fin m ↦ U) W).toEquiv.subsingleton_congr.mpr
    (@Pi.instSubsingleton _ _ fun _ ↦ hU)
  have hPair := (ext1ProdLeft K V W).toEquiv.subsingleton_congr.mp
    ((e.ext1EquivLeft W).toEquiv.subsingleton_congr.mp hPow)
  exact ⟨fun a b ↦ (Prod.mk.inj (hPair.elim (0, a) (0, b))).2⟩

/-- `Ext1(W, U) = 0` propagates to `Ext1(W, V) = 0` for all `V ∈ add(U)`. -/
theorem inAdd_ext1_right {U V W : SpeciesRep hB₀}
    (hU : Subsingleton (RepExt1 W U)) (hUV : InAdd U V) : Subsingleton (RepExt1 W V) := by
  rcases hUV with ⟨m, K, ⟨e⟩⟩
  have hPow := (ext1PiRight W (fun _ : Fin m ↦ U)).toEquiv.subsingleton_congr.mpr
    (@Pi.instSubsingleton _ _ fun _ ↦ hU)
  have hPair := (ext1ProdRight W K V).toEquiv.subsingleton_congr.mp
    ((e.ext1EquivRight W).toEquiv.subsingleton_congr.mpr hPow)
  exact ⟨fun a b ↦ (Prod.mk.inj (hPair.elim (0, a) (0, b))).2⟩

/-- `Hom(U, W) = 0` propagates to `Hom(V, W) = 0` for all `V ∈ add(U)`. -/
theorem inAdd_hom_left {U V W : SpeciesRep hB₀}
    (hU : Subsingleton (RepHom U W)) (hUV : InAdd U V) : Subsingleton (RepHom V W) := by
  rcases hUV with ⟨m, K, ⟨e⟩⟩
  have hPow := (homPiLeft (fun _ : Fin m ↦ U) W).toEquiv.subsingleton_congr.mpr
    (@Pi.instSubsingleton _ _ fun _ ↦ hU)
  have hPair := (homProdLeft K V W).toEquiv.subsingleton_congr.mp
    ((e.homEquivLeft W).toEquiv.subsingleton_congr.mp hPow)
  exact ⟨fun a b ↦ (Prod.mk.inj (hPair.elim (0, a) (0, b))).2⟩

/-- `Hom(W, U) = 0` propagates to `Hom(W, V) = 0` for all `V ∈ add(U)`. -/
theorem inAdd_hom_right {U V W : SpeciesRep hB₀}
    (hU : Subsingleton (RepHom W U)) (hUV : InAdd U V) : Subsingleton (RepHom W V) := by
  rcases hUV with ⟨m, K, ⟨e⟩⟩
  have hPow := (homPiRight W (fun _ : Fin m ↦ U)).toEquiv.subsingleton_congr.mpr
    (@Pi.instSubsingleton _ _ fun _ ↦ hU)
  have hPair := (homProdRight W K V).toEquiv.subsingleton_congr.mp
    ((e.homEquivRight W).toEquiv.subsingleton_congr.mpr hPow)
  exact ⟨fun a b ↦ (Prod.mk.inj (hPair.elim (0, a) (0, b))).2⟩

/-- `powRep (piRep M) m ≅ piRep (fun p : Fin m × ι ↦ M p.2)`. -/
def RepIso.powPi {ι : Type} [Fintype ι] (M : ι → SpeciesRep hB₀) (m : ℕ) :
    RepIso (powRep (piRep M) m) (piRep (fun p : Fin m × ι ↦ M p.2)) :=
  RepIso.ofBijective
    (piMk fun p ↦ (piProj M p.2).comp (piProj (fun _ : Fin m ↦ piRep M) p.1))
    (fun _ _ _ h ↦ funext fun s ↦ funext fun t ↦ congr_fun h (s, t))
    (fun _ y ↦ ⟨fun s t ↦ y (s, t), funext fun _ ↦ rfl⟩)

/-- An indecomposable representation lies in `add(⨁ M_a)` iff it is isomorphic to some `M_a`. -/
theorem inAdd_piRep_indec_iff {ι : Type} [Fintype ι] {M : ι → SpeciesRep hB₀}
    (hM : ∀ a, IsIndec (M a)) {V : SpeciesRep hB₀} (hV : IsIndec V) :
    InAdd (piRep M) V ↔ ∃ a : ι, Nonempty (RepIso V (M a)) := by
  constructor
  · rintro ⟨m, K, ⟨e⟩⟩
    have e' : RepIso (prodRep V K) (piRep (fun p : Fin m × ι ↦ M p.2)) :=
      (RepIso.prodComm V K).trans (e.trans (RepIso.powPi M m))
    rcases exists_iso_of_indec_directSummand hV (fun p : Fin m × ι ↦ hM p.2) e'
      with ⟨⟨_, a⟩, hIso⟩
    exact ⟨a, hIso⟩
  · rintro ⟨a, ⟨e⟩⟩
    classical
    let toF : ∀ b : ι,
        RepHom (prodRep (piRep fun c : {c : ι // c ≠ a} ↦ M c.1) (M a)) (M b) :=
      fun b ↦ if h : b = a then
        (h ▸ prodSnd (piRep fun c : {c : ι // c ≠ a} ↦ M c.1) (M a))
      else (piProj (fun c : {c : ι // c ≠ a} ↦ M c.1) ⟨b, h⟩).comp (prodFst _ _)
    let e1 : RepIso (prodRep (piRep fun b : {b : ι // b ≠ a} ↦ M b.1) (M a)) (piRep M) :=
      { toHom := piMk toF
        invHom := prodMk (piMk fun c : {c : ι // c ≠ a} ↦ piProj M c.1) (piProj M a)
        inv_comp := by
          ext i p; refine Prod.ext (funext fun c ↦ ?_) ?_
          · change (toF c.1).apply i p = p.1 c; simp [toF, c.2]; rfl
          · change (toF a).apply i p = p.2; simp [toF]; rfl
        comp_inv := by
          ext i y; funext b; change (toF b).apply i (fun c ↦ y c.1, y a) = y b
          by_cases h : b = a
          · subst h; simp [toF]
          · simp [toF, h]; rfl }
    exact inAdd_of_iso e.symm (inAdd_directSummand e1 (inAdd_self (piRep M)))

/-- Any representation in `add(⨁ M_a)` (with `M_a` indecomposable) has dimension vector equal to
a `ℕ`-linear combination of the `dimVec (M a)`. -/
theorem inAdd_piRep_dimVec_sum_nat {ι : Type} [Fintype ι]
    {M : ι → SpeciesRep hB₀} (hM : ∀ a, IsIndec (M a)) {V : SpeciesRep hB₀}
    (hV : InAdd (piRep M) V) :
    ∃ c : ι → ℕ, V.dimVec = ∑ a : ι, (c a : ℤ) • (M a).dimVec := by
  classical
  rcases exists_indec_decomp V with ⟨r, F, hF, ⟨eF⟩⟩
  have hFinAdd : ∀ t : Fin r, ∃ a : ι, Nonempty (RepIso (F t) (M a)) := fun t ↦ by
    refine (inAdd_piRep_indec_iff hM (hF t)).mp ?_
    cases r with
    | zero => exact Fin.elim0 t
    | succ r' =>
      exact inAdd_directSummand
        ((RepIso.prodComm _ _).trans ((RepIso.piSplitAt F t).symm.trans eF.symm)) hV
  choose idx hidx using hFinAdd
  refine ⟨fun a ↦ (Finset.univ.filter fun t : Fin r ↦ idx t = a).card, ?_⟩
  rw [eF.dimVec_eq, dimVec_piRep]
  simp_rw [fun t : Fin r ↦ (Classical.choice (hidx t)).dimVec_eq]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2],
    Finset.sum_const, nsmul_eq_mul]

/-- Direct sum of all relative projectives $\bar{P}_v$ ($v \notin Q$) in $\mathcal{C}_Q$. -/
abbrev relProjSum (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) : SpeciesRep hB₀ :=
  piRep (fun v : {v : Fin n // v ∉ Q} ↦ relProjRep hB₀ hacyc Q v.1)

/-- Every relative projective object in $\mathcal{C}_Q$ lies in `InAdd (relProjSum Q)`. -/
theorem relProj_inAdd_relProjSum (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (Q : Finset (Fin n)) (K : SpeciesRep hB₀) (hKQ : InSubcat Q K)
    (hProj : ∀ W : SpeciesRep hB₀, InSubcat Q W → Subsingleton (RepExt1 K W)) :
    InAdd (relProjSum hB₀ hacyc Q) K := by
  classical
  let ι := (v : {v : Fin n // v ∉ Q}) × Fin (Module.finrank (VertexField d v.1) (K.space v.1))
  let bas : ∀ v : {v : Fin n // v ∉ Q},
      Module.Basis (Fin (Module.finrank (VertexField d v.1) (K.space v.1)))
        (VertexField d v.1) (K.space v.1) :=
    fun v ↦ Module.finBasis (VertexField d v.1) (K.space v.1)
  let F : ι → SpeciesRep hB₀ := fun t ↦ relProjRep hB₀ hacyc Q t.1.1
  let φ : ∀ t : ι, RepHom (F t) K := fun t ↦
    (homRelProjEquiv hB₀ hacyc Q t.1.1 K hKQ).symm (bas t.1 t.2)
  let Φ : RepHom (piRep F) K := piCoprod φ
  have hΦ_epi : Φ.IsEpi := fun v y ↦ by
    by_cases hv : v ∈ Q
    · exact ⟨0, (hKQ v hv).elim _ _⟩
    · let v' : {v : Fin n // v ∉ Q} := ⟨v, hv⟩
      let gen : (relProjRep hB₀ hacyc Q v).space v :=
        (relProjTrace hB₀ hacyc Q v).quotMk.apply v (projGen hB₀ hacyc v)
      let x : (piRep F).space v := fun t ↦
        if h : t.1 = v' then
          cast (congr_arg (fun u : {u : Fin n // u ∉ Q} ↦
            (relProjRep hB₀ hacyc Q u.1).space v) h.symm)
            (((bas v').repr y (cast (congr_arg (fun u : {u : Fin n // u ∉ Q} ↦
              Fin (Module.finrank (VertexField d u.1) (K.space u.1))) h) t.2)) • gen)
        else 0
      refine ⟨x, ?_⟩
      dsimp only [Φ]; rw [piCoprod_apply]
      have hsub : ∑ t : ι, (φ t).apply v (x t) =
          ∑ s : Fin (Module.finrank (VertexField d v) (K.space v)),
            (φ ⟨v', s⟩).apply v (x ⟨v', s⟩) := by
        rw [Fintype.sum_sigma]
        exact Finset.sum_eq_single v'
          (fun u _ huv ↦ Finset.sum_eq_zero fun s _ ↦ by
            have h0 : x ⟨u, s⟩ = 0 := by simp [x, huv]
            rw [h0, map_zero])
          (fun h ↦ absurd (Finset.mem_univ v') h)
      rw [hsub]
      have hterm : ∀ s : Fin (Module.finrank (VertexField d v) (K.space v)),
          (φ ⟨v', s⟩).apply v (x ⟨v', s⟩) = ((bas v').repr y s) • bas v' s := fun s ↦ by
        have hxs : x ⟨v', s⟩ = ((bas v').repr y s) • gen := by simp [x]
        rw [hxs, map_smul]; congr 1
        exact (homRelProjEquiv hB₀ hacyc Q v K hKQ).apply_symm_apply (bas v' s)
      simp_rw [hterm]; exact (bas v').sum_repr y
  have hse : ShortExact (Subrep.ker Φ).incl Φ :=
    { mono := (Subrep.ker Φ).incl_isMono
      epi := hΦ_epi
      exact := fun i ↦ Submodule.range_subtype (LinearMap.ker (Φ.apply i)) }
  have hKerQ : InSubcat Q (Subrep.ker Φ).toRep :=
    inSubcat_of_mono (Subrep.ker Φ).incl_isMono
      (inSubcat_piRep fun t ↦ inSubcat_relProjRep hB₀ hacyc Q t.1.1)
  have hext : Subsingleton (RepExt1 K (Subrep.ker Φ).toRep) := hProj _ hKerQ
  rcases hse.splits_right_iff_extClass_eq_zero.mpr (Subsingleton.elim _ _) with ⟨s, hs⟩
  have hPi_in : InAdd (relProjSum hB₀ hacyc Q) (piRep F) := inAdd_piRep fun t ↦
    (inAdd_piRep_indec_iff
      (fun u : {u : Fin n // u ∉ Q} ↦ isIndec_relProjRep hB₀ hacyc Q u.2)
      (isIndec_relProjRep hB₀ hacyc Q t.1.2)).mpr ⟨t.1, ⟨RepIso.refl _⟩⟩
  exact inAdd_directSummand (hse.isoProdOfSplitsRight s hs) hPi_in

end SubcatAndAdd

/-! ### 3. Support Tilting Tuples `SupportTilt` -/

section SupportTilting

/-- A support tilting `n`-tuple for the acyclic species `(B₀, d)`: each entry is either an
indecomposable representation `Sum.inl X` or a shifted projective `P_v[1]` (`Sum.inr v`),
mutually rigid, pairwise non-isomorphic, vanishing on all shifted vertices, with matching
endomorphism dimensions `(d i).toNat`. -/
structure SupportTilt (hB₀ : B₀.IsSkewSymmetrizer d) where
  /-- The `i`-th entry: either an indecomposable representation or a shifted projective vertex. -/
  item : Fin n → SpeciesRep hB₀ ⊕ Fin n
  /-- Every representation entry `Sum.inl X` is indecomposable. -/
  indec : ∀ i X, item i = Sum.inl X → IsIndec X
  /-- Distinct representation entries are pairwise non-isomorphic. -/
  pair_rep : ∀ i j X Y, i ≠ j → item i = Sum.inl X → item j = Sum.inl Y →
    IsEmpty (RepIso X Y)
  /-- Distinct shifted projective entries have distinct vertices. -/
  pair_shift : ∀ i j u v, i ≠ j → item i = Sum.inr u → item j = Sum.inr v → u ≠ v
  /-- Representation entries are mutually rigid (`Ext1(X, Y) = 0`). -/
  rigid : ∀ i j X Y, item i = Sum.inl X → item j = Sum.inl Y →
    Subsingleton (RepExt1 X Y)
  /-- Every representation entry vanishes at every shifted projective vertex. -/
  vanish : ∀ i j X q, item i = Sum.inl X → item j = Sum.inr q →
    Subsingleton (X.space q)
  /-- Endomorphism dimension matches `(d i).toNat` (and `(d v).toNat = (d i).toNat` on shifts). -/
  end_dim : ∀ i, match item i with
    | Sum.inl X => Module.finrank (ZMod 2) (RepHom X X) = (d i).toNat
    | Sum.inr v => (d v).toNat = (d i).toNat

namespace SupportTilt

/-- The `i`-th `g`-vector of a support tilting tuple `T`. -/
def gVec (T : SupportTilt hB₀) (i : Fin n) : Fin n → ℤ :=
  match T.item i with
  | Sum.inl X => dimVecToGVec B₀ X.dimVec
  | Sum.inr v => -Pi.single v (1 : ℤ)

/-- Definitional unfolding of `SupportTilt.gVec`. -/
theorem gVec_def (T : SupportTilt hB₀) (i : Fin n) :
    T.gVec i =
      match T.item i with
      | Sum.inl X => dimVecToGVec B₀ X.dimVec
      | Sum.inr v => -Pi.single v (1 : ℤ) := rfl

/-- The `g`-vector at a representation entry `Sum.inl X` is `dimVecToGVec B₀ X.dimVec`. -/
@[simp]
theorem gVec_of_item_inl {T : SupportTilt hB₀} {i : Fin n} {X : SpeciesRep hB₀}
    (h : T.item i = Sum.inl X) : T.gVec i = dimVecToGVec B₀ X.dimVec := by
  rw [gVec, h]

/-- The `g`-vector at a shifted projective entry `Sum.inr v` is `-Pi.single v 1`. -/
@[simp]
theorem gVec_of_item_inr {T : SupportTilt hB₀} {i v : Fin n}
    (h : T.item i = Sum.inr v) : T.gVec i = -Pi.single v (1 : ℤ) := by
  rw [gVec, h]

/-- The initial support tilting tuple `(P_0, ..., P_{n-1})`. -/
def init (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) :
    SupportTilt hB₀ where
  item i := Sum.inl (projRep hB₀ hacyc i)
  indec i _ h := by cases h; exact isIndec_projRep hB₀ hacyc i
  pair_rep i j _ _ hij h1 h2 := by
    cases h1; cases h2
    have h := relProjRep_pair_nonIso hB₀ hacyc ∅
      (Finset.notMem_empty i) (Finset.notMem_empty j) hij
    refine ⟨fun e ↦ h.false ?_⟩
    have hIso : ∀ v : Fin n,
        RepIso (relProjRep hB₀ hacyc ∅ v) (projRep hB₀ hacyc v) := fun v ↦ by
      have hbot : ∀ t, (relProjTrace hB₀ hacyc ∅ v).sub t = ⊥ := fun t ↦ by
        rw [eq_bot_iff]; intro w hw
        rcases (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw with ⟨c, hc, rfl⟩
        rw [Finsupp.sum]
        refine Submodule.sum_mem _ fun g _ ↦ ?_
        rcases hc g with ⟨x, hx⟩
        have hx0 : x = 0 := funext fun q ↦ (Finset.notMem_empty q.1 q.2).elim
        rw [← hx, hx0, map_zero]; exact Submodule.zero_mem _
      refine RepIso.ofBijective ((relProjTrace hB₀ hacyc ∅ v).liftQ (RepHom.id _)
        (fun t ↦ by rw [hbot t]; exact bot_le)) ?_ (fun _ u ↦ ⟨Submodule.Quotient.mk u, rfl⟩)
      intro _ x₁ x₂ hx
      induction x₁ using Submodule.Quotient.induction_on with | _ u₁ =>
      induction x₂ using Submodule.Quotient.induction_on with | _ u₂ =>
        have hu : u₁ = u₂ := hx; subst hu; rfl
    exact ((hIso i).trans e).trans (hIso j).symm
  pair_shift _ _ _ _ _ h := by cases h
  rigid i _ _ _ h1 h2 := by cases h1; cases h2; exact ext1_projRep_subsingleton hB₀ hacyc i _
  vanish _ _ _ _ _ h := by cases h
  end_dim i := finrank_end_projRep hB₀ hacyc i

/-- The `i`-th `g`-vector of the initial tuple `SupportTilt.init` is `Pi.single i 1`. -/
theorem init_gVec (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (i : Fin n) :
    (init hB₀ hacyc).gVec i = Pi.single i (1 : ℤ) :=
  dimVecToGVec_projRep hB₀ hacyc i

/-- Indices `j ≠ k` where `T.item j` is a representation (`Sum.inl`). -/
def restRepIdx (T : SupportTilt hB₀) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j ≠ k ∧ (T.item j).isLeft

/-- Membership characterization for `SupportTilt.restRepIdx`. -/
@[simp]
theorem mem_restRepIdx_iff (T : SupportTilt hB₀) (k j : Fin n) :
    j ∈ T.restRepIdx k ↔ j ≠ k ∧ (T.item j).isLeft := by
  simp [restRepIdx]

/-- Indices `j ≠ k` where `T.item j` is a shifted projective (`Sum.inr`). -/
def restShiftIdx (T : SupportTilt hB₀) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j ≠ k ∧ (T.item j).isRight

/-- Set `Q_k ⊆ Fin n` of vertices appearing as shifted projectives at indices `j ≠ k`. -/
def restQ (T : SupportTilt hB₀) (k : Fin n) : Finset (Fin n) :=
  (T.restShiftIdx k).image fun j ↦ match T.item j with
    | Sum.inl _ => j
    | Sum.inr v => v

/-- A vertex `v` lies in `T.restQ k` iff `T.item j = Sum.inr v` for some `j ≠ k`. -/
theorem mem_restQ_iff (T : SupportTilt hB₀) (k v : Fin n) :
    v ∈ T.restQ k ↔ ∃ j : Fin n, j ≠ k ∧ T.item j = Sum.inr v := by
  simp only [restQ, Finset.mem_image, restShiftIdx, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hjk, hR⟩, hj⟩
    cases h : T.item j with
    | inl _ => simp [h] at hR
    | inr w => simp only [h] at hj; subst hj; exact ⟨j, hjk, h⟩
  · rintro ⟨j, hjk, hj⟩; exact ⟨j, ⟨hjk, by simp [hj]⟩, by simp [hj]⟩

/-- The shifted vertex set `T.restQ k` has the same cardinality as `T.restShiftIdx k`. -/
theorem card_restQ_eq_card_restShiftIdx (T : SupportTilt hB₀) (k : Fin n) :
    (T.restQ k).card = (T.restShiftIdx k).card := by
  unfold restQ
  refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ hf ↦ ?_
  simp only [Finset.mem_coe, restShiftIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    at hj₁ hj₂
  cases h1 : T.item j₁ with
  | inl _ => simp [h1] at hj₁
  | inr v₁ =>
    cases h2 : T.item j₂ with
    | inl _ => simp [h2] at hj₂
    | inr v₂ =>
      have hv : v₁ = v₂ := by simpa [h1, h2] using hf
      by_contra hne; exact T.pair_shift j₁ j₂ v₁ v₂ hne h1 h2 hv

/-- Remaining representation and shifted counts satisfy `|restRepIdx k| + |restQ k| + 1 = n`. -/
theorem card_restRepIdx_add_restQ_add_one (T : SupportTilt hB₀) (k : Fin n) :
    (T.restRepIdx k).card + (T.restQ k).card + 1 = n := by
  classical
  rw [card_restQ_eq_card_restShiftIdx]
  have hdisj : Disjoint (T.restRepIdx k) (T.restShiftIdx k) :=
    Finset.disjoint_left.mpr fun j hL hR ↦ by
      simp only [restRepIdx, restShiftIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hL hR
      cases hj : T.item j <;> simp [hj] at hL hR
  have hunion : T.restRepIdx k ∪ T.restShiftIdx k = Finset.univ.erase k := by
    ext j
    simp only [Finset.mem_union, restRepIdx, restShiftIdx, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase]
    cases T.item j <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt; omega

/-- Representation summand indexed by `a : T.restRepIdx k`. -/
def restRepFamily (T : SupportTilt hB₀) (k : Fin n) (a : T.restRepIdx k) : SpeciesRep hB₀ :=
  match h : T.item a.1 with
  | Sum.inl X => X
  | Sum.inr _ => absurd ((Finset.mem_filter.mp a.2).2.2) (by simp [h])

/-- At `a : T.restRepIdx k`, `T.item a.1` equals `Sum.inl (T.restRepFamily k a)`. -/
theorem item_eq_inl_restRepFamily (T : SupportTilt hB₀) (k : Fin n) (a : T.restRepIdx k) :
    T.item a.1 = Sum.inl (T.restRepFamily k a) := by
  unfold restRepFamily
  split
  · rename_i X h; exact h
  · rename_i v h; exact absurd ((Finset.mem_filter.mp a.2).2.2) (by simp [h])

/-- Direct sum $U_k = \bigoplus_{j \ne k,\, \text{inl}} T_j$ of the remaining representation
summands. -/
abbrev restRep (T : SupportTilt hB₀) (k : Fin n) : SpeciesRep hB₀ :=
  piRep (T.restRepFamily k)

/-- Every summand `T.restRepFamily k a` is indecomposable. -/
theorem restRepFamily_indec (T : SupportTilt hB₀) (k : Fin n) (a : T.restRepIdx k) :
    IsIndec (T.restRepFamily k a) :=
  T.indec a.1 _ (T.item_eq_inl_restRepFamily k a)

/-- Distinct summands of `T.restRepFamily k` are non-isomorphic. -/
theorem restRepFamily_pair_nonIso (T : SupportTilt hB₀) (k : Fin n)
    {a b : T.restRepIdx k} (hab : a ≠ b) :
    IsEmpty (RepIso (T.restRepFamily k a) (T.restRepFamily k b)) :=
  T.pair_rep a.1 b.1 _ _ (fun h ↦ hab (Subtype.ext h))
    (T.item_eq_inl_restRepFamily k a) (T.item_eq_inl_restRepFamily k b)

/-- Summands of `T.restRepFamily k` are mutually rigid. -/
theorem restRepFamily_rigid (T : SupportTilt hB₀) (k : Fin n) (a b : T.restRepIdx k) :
    Subsingleton (RepExt1 (T.restRepFamily k a) (T.restRepFamily k b)) :=
  T.rigid a.1 b.1 _ _ (T.item_eq_inl_restRepFamily k a) (T.item_eq_inl_restRepFamily k b)

/-- Every summand of `T.restRepFamily k` lies in `InSubcat (T.restQ k)`. -/
theorem restRepFamily_inSubcat (T : SupportTilt hB₀) (k : Fin n) (a : T.restRepIdx k) :
    InSubcat (T.restQ k) (T.restRepFamily k a) := fun q hq ↦ by
  rcases (T.mem_restQ_iff k q).mp hq with ⟨j, _, hj⟩
  exact T.vanish a.1 j _ q (T.item_eq_inl_restRepFamily k a) hj

/-- The direct sum `T.restRep k` lies in `InSubcat (T.restQ k)`. -/
theorem restRep_inSubcat (T : SupportTilt hB₀) (k : Fin n) :
    InSubcat (T.restQ k) (T.restRep k) :=
  inSubcat_piRep fun a ↦ T.restRepFamily_inSubcat k a

/-- The direct sum `T.restRep k` is self-rigid (`Ext1(U_k, U_k) = 0`). -/
theorem restRep_rigid (T : SupportTilt hB₀) (k : Fin n) :
    Subsingleton (RepExt1 (T.restRep k) (T.restRep k)) :=
  (ext1PiLeft (T.restRepFamily k) _).toEquiv.subsingleton_congr.mpr
    (@Pi.instSubsingleton _ _ fun a ↦
      (ext1PiRight _ (T.restRepFamily k)).toEquiv.subsingleton_congr.mpr
        (@Pi.instSubsingleton _ _ fun b ↦ T.restRepFamily_rigid k a b))

/-- An indecomposable `V` lies in `add(U_k)` iff it is isomorphic to some summand of `U_k`. -/
theorem inAdd_restRep_indec_iff (T : SupportTilt hB₀) (k : Fin n) {V : SpeciesRep hB₀}
    (hV : IsIndec V) :
    InAdd (T.restRep k) V ↔ ∃ a : T.restRepIdx k, Nonempty (RepIso V (T.restRepFamily k a)) :=
  inAdd_piRep_indec_iff (T.restRepFamily_indec k) hV

/-- If `T.item k = Sum.inl X`, then `X` does not belong to `add(U_k)`. -/
theorem item_inl_not_inAdd_restRep (T : SupportTilt hB₀) (k : Fin n) {X : SpeciesRep hB₀}
    (hX : T.item k = Sum.inl X) :
    ¬ InAdd (T.restRep k) X := by
  intro hin
  rcases (T.inAdd_restRep_indec_iff k (T.indec k X hX)).mp hin with ⟨a, ⟨e⟩⟩
  have hak : k ≠ a.1 := Ne.symm (Finset.mem_filter.mp a.2).2.1
  exact (T.pair_rep k a.1 X _ hak hX (T.item_eq_inl_restRepFamily k a)).false e

/-- If `T.item k = Sum.inl X`, then `X` lies in `InSubcat (T.restQ k)`. -/
theorem item_inl_inSubcat (T : SupportTilt hB₀) (k : Fin n) {X : SpeciesRep hB₀}
    (hX : T.item k = Sum.inl X) : InSubcat (T.restQ k) X := fun q hq ↦ by
  rcases (T.mem_restQ_iff k q).mp hq with ⟨j, _, hj⟩
  exact T.vanish k j X q hX hj

/-- If `T.item k = Sum.inl X`, then `Ext1(X, U_k) = 0`. -/
theorem item_inl_ext1_restRep (T : SupportTilt hB₀) (k : Fin n) {X : SpeciesRep hB₀}
    (hX : T.item k = Sum.inl X) : Subsingleton (RepExt1 X (T.restRep k)) :=
  (ext1PiRight X (T.restRepFamily k)).toEquiv.subsingleton_congr.mpr
    (@Pi.instSubsingleton _ _ fun a ↦
      T.rigid k a.1 X _ hX (T.item_eq_inl_restRepFamily k a))

/-- If `T.item k = Sum.inl X`, then `Ext1(U_k, X) = 0`. -/
theorem restRep_ext1_item_inl (T : SupportTilt hB₀) (k : Fin n) {X : SpeciesRep hB₀}
    (hX : T.item k = Sum.inl X) : Subsingleton (RepExt1 (T.restRep k) X) :=
  (ext1PiLeft (T.restRepFamily k) X).toEquiv.subsingleton_congr.mpr
    (@Pi.instSubsingleton _ _ fun a ↦
      T.rigid a.1 k _ X (T.item_eq_inl_restRepFamily k a) hX)

/-- Any two mutually rigid indecomposable complements of `(U_k, Q_k)` outside `add(U_k)` are
isomorphic (from `card_rigid_add_card_le`). -/
theorem rigid_complement_iso_of_mutual (T : SupportTilt hB₀) (k : Fin n)
    {M₁ M₂ : SpeciesRep hB₀}
    (h1 : IsIndec M₁) (h2 : IsIndec M₂)
    (hQ1 : InSubcat (T.restQ k) M₁) (hQ2 : InSubcat (T.restQ k) M₂)
    (hnot1 : ¬ InAdd (T.restRep k) M₁) (hnot2 : ¬ InAdd (T.restRep k) M₂)
    (hU1 : Subsingleton (RepExt1 (T.restRep k) M₁))
    (h1U : Subsingleton (RepExt1 M₁ (T.restRep k)))
    (hU2 : Subsingleton (RepExt1 (T.restRep k) M₂))
    (h2U : Subsingleton (RepExt1 M₂ (T.restRep k)))
    (h11 : Subsingleton (RepExt1 M₁ M₁)) (h22 : Subsingleton (RepExt1 M₂ M₂))
    (h12 : Subsingleton (RepExt1 M₁ M₂)) (h21 : Subsingleton (RepExt1 M₂ M₁)) :
    Nonempty (RepIso M₁ M₂) := by
  by_contra hno
  have hEmpty : IsEmpty (RepIso M₁ M₂) := ⟨fun e ↦ hno ⟨e⟩⟩
  let r := (T.restRepIdx k).card
  let eqv : Fin r ≃ T.restRepIdx k :=
    (finCongr (Fintype.card_coe (T.restRepIdx k)).symm).trans (Fintype.equivFin _).symm
  let M : Fin (r + 2) → SpeciesRep hB₀ := fun t ↦
    if h1t : t.1 < r then T.restRepFamily k (eqv ⟨t.1, h1t⟩)
    else if t.1 = r then M₁ else M₂
  have hM_ind : ∀ t, IsIndec (M t) := fun t ↦ by
    dsimp only [M]; split_ifs; exacts [T.restRepFamily_indec k _, h1, h2]
  have hM_Q : ∀ t, InSubcat (T.restQ k) (M t) := fun t ↦ by
    dsimp only [M]; split_ifs; exacts [T.restRepFamily_inSubcat k _, hQ1, hQ2]
  have hExt_Ua : ∀ (a : T.restRepIdx k) (W : SpeciesRep hB₀),
      Subsingleton (RepExt1 (T.restRep k) W) →
      Subsingleton (RepExt1 (T.restRepFamily k a) W) := fun a _ hW ↦
    inAdd_ext1_left hW ((T.inAdd_restRep_indec_iff k (T.restRepFamily_indec k a)).mpr
      ⟨a, ⟨RepIso.refl _⟩⟩)
  have hExt_aU : ∀ (a : T.restRepIdx k) (W : SpeciesRep hB₀),
      Subsingleton (RepExt1 W (T.restRep k)) →
      Subsingleton (RepExt1 W (T.restRepFamily k a)) := fun a _ hW ↦
    inAdd_ext1_right hW ((T.inAdd_restRep_indec_iff k (T.restRepFamily_indec k a)).mpr
      ⟨a, ⟨RepIso.refl _⟩⟩)
  have hM_ext : ∀ s t, Subsingleton (RepExt1 (M s) (M t)) := fun s t ↦ by
    dsimp only [M]; split_ifs
    exacts [T.restRepFamily_rigid k _ _, hExt_Ua _ M₁ hU1, hExt_Ua _ M₂ hU2,
      hExt_aU _ M₁ h1U, h11, h12, hExt_aU _ M₂ h2U, h21, h22]
  have hM_pair : ∀ s t, s ≠ t → IsEmpty (RepIso (M s) (M t)) := fun s t hst ↦ by
    dsimp only [M]; split_ifs with hs ht htr hsr ht htr ht htr
    · exact T.restRepFamily_pair_nonIso k (fun heq ↦ hst (Fin.ext
        (congr_arg (Fin.val : Fin r → ℕ) (eqv.injective heq))))
    · exact ⟨fun e ↦ hnot1 ((T.inAdd_restRep_indec_iff k h1).mpr ⟨_, ⟨e.symm⟩⟩)⟩
    · exact ⟨fun e ↦ hnot2 ((T.inAdd_restRep_indec_iff k h2).mpr ⟨_, ⟨e.symm⟩⟩)⟩
    · exact ⟨fun e ↦ hnot1 ((T.inAdd_restRep_indec_iff k h1).mpr ⟨_, ⟨e⟩⟩)⟩
    · exact absurd (Fin.ext (hsr.trans htr.symm)) hst
    · exact hEmpty
    · exact ⟨fun e ↦ hnot2 ((T.inAdd_restRep_indec_iff k h2).mpr ⟨_, ⟨e⟩⟩)⟩
    · exact ⟨fun e ↦ hEmpty.false e.symm⟩
    · exact absurd (Fin.ext (by omega)) hst
  have hle := card_rigid_add_card_le M hM_ind hM_pair hM_ext (T.restQ k) hM_Q
  have hcard := T.card_restRepIdx_add_restQ_add_one k; omega

/-- At most one vertex `v ∉ Q_k` can annihilate `U_k`. -/
theorem rigid_shift_unique (T : SupportTilt hB₀) (k : Fin n) {v₁ v₂ : Fin n}
    (hv₁ : v₁ ∉ T.restQ k) (hv₂ : v₂ ∉ T.restQ k)
    (h1 : Subsingleton ((T.restRep k).space v₁))
    (h2 : Subsingleton ((T.restRep k).space v₂)) :
    v₁ = v₂ := by
  by_contra hne
  let Q' : Finset (Fin n) := insert v₁ (insert v₂ (T.restQ k))
  have hQ'_card : Q'.card = (T.restQ k).card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [Finset.mem_insert, hne, hv₁]),
      Finset.card_insert_of_notMem hv₂]
  let r := (T.restRepIdx k).card
  let eqv : Fin r ≃ T.restRepIdx k :=
    (finCongr (Fintype.card_coe (T.restRepIdx k)).symm).trans (Fintype.equivFin _).symm
  let M : Fin r → SpeciesRep hB₀ := fun t ↦ T.restRepFamily k (eqv t)
  have hMQ' : ∀ t, InSubcat Q' (M t) := fun t q hq ↦ by
    simp only [Q', Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hq
    · exact ⟨fun x y ↦ by
        simpa using congr_fun (h1.elim (Pi.single (eqv t) x) (Pi.single (eqv t) y)) (eqv t)⟩
    · exact ⟨fun x y ↦ by
        simpa using congr_fun (h2.elim (Pi.single (eqv t) x) (Pi.single (eqv t) y)) (eqv t)⟩
    · exact T.restRepFamily_inSubcat k (eqv t) q hq
  have hle := card_rigid_add_card_le M (fun t ↦ T.restRepFamily_indec k (eqv t))
    (fun a b hab ↦ T.restRepFamily_pair_nonIso k (fun heq ↦ hab (eqv.injective heq)))
    (fun a b ↦ T.restRepFamily_rigid k (eqv a) (eqv b)) Q' hMQ'
  have hcard := T.card_restRepIdx_add_restQ_add_one k; omega

/-- If `v₀ ∉ Q_k` annihilates `U_k`, then any indecomposable complement `X` of `(U_k, Q_k)`
outside `add(U_k)` must be nontrivial at vertex `v₀`. -/
theorem complement_nontrivial_at_vanishing (T : SupportTilt hB₀) (k : Fin n) {v₀ : Fin n}
    (hv₀ : v₀ ∉ T.restQ k) (hU0 : Subsingleton ((T.restRep k).space v₀))
    {X : SpeciesRep hB₀} (hX : IsIndec X) (hXQ : InSubcat (T.restQ k) X)
    (hXnot : ¬ InAdd (T.restRep k) X)
    (hUX : Subsingleton (RepExt1 (T.restRep k) X))
    (hXU : Subsingleton (RepExt1 X (T.restRep k)))
    (hXX : Subsingleton (RepExt1 X X)) :
    ¬ Subsingleton (X.space v₀) := by
  intro hX0
  let Q' : Finset (Fin n) := insert v₀ (T.restQ k)
  have hQ'_card : Q'.card = (T.restQ k).card + 1 := Finset.card_insert_of_notMem hv₀
  let r := (T.restRepIdx k).card
  let eqv : Fin r ≃ T.restRepIdx k :=
    (finCongr (Fintype.card_coe (T.restRepIdx k)).symm).trans (Fintype.equivFin _).symm
  let M : Fin (r + 1) → SpeciesRep hB₀ := fun t ↦
    if ht : t.1 < r then T.restRepFamily k (eqv ⟨t.1, ht⟩) else X
  have hExt_Ua : ∀ a : T.restRepIdx k, Subsingleton (RepExt1 (T.restRepFamily k a) X) := fun a ↦
    inAdd_ext1_left hUX ((T.inAdd_restRep_indec_iff k (T.restRepFamily_indec k a)).mpr
      ⟨a, ⟨RepIso.refl _⟩⟩)
  have hExt_aU : ∀ a : T.restRepIdx k, Subsingleton (RepExt1 X (T.restRepFamily k a)) := fun a ↦
    inAdd_ext1_right hXU ((T.inAdd_restRep_indec_iff k (T.restRepFamily_indec k a)).mpr
      ⟨a, ⟨RepIso.refl _⟩⟩)
  have hMQ' : ∀ t, InSubcat Q' (M t) := fun t q hq ↦ by
    simp only [Q', Finset.mem_insert] at hq; dsimp only [M]
    split_ifs with ht
    · rcases hq with rfl | hq
      · exact ⟨fun x y ↦ by
          simpa using congr_fun
            (hU0.elim (Pi.single (eqv ⟨t.1, ht⟩) x) (Pi.single (eqv ⟨t.1, ht⟩) y)) (eqv ⟨t.1, ht⟩)⟩
      · exact T.restRepFamily_inSubcat k _ q hq
    · rcases hq with rfl | hq
      · exact hX0
      · exact hXQ q hq
  have hle := card_rigid_add_card_le M
    (fun t ↦ by dsimp only [M]; split_ifs; exacts [T.restRepFamily_indec k _, hX])
    (fun a b hab ↦ by
      dsimp only [M]; split_ifs with ha hb
      · exact T.restRepFamily_pair_nonIso k (fun heq ↦ hab (Fin.ext
          (congr_arg (Fin.val : Fin r → ℕ) (eqv.injective heq))))
      · exact ⟨fun e ↦ hXnot ((T.inAdd_restRep_indec_iff k hX).mpr ⟨_, ⟨e.symm⟩⟩)⟩
      · exact ⟨fun e ↦ hXnot ((T.inAdd_restRep_indec_iff k hX).mpr ⟨_, ⟨e⟩⟩)⟩
      · exact absurd (Fin.ext (by omega)) hab)
    (fun a b ↦ by
      dsimp only [M]; split_ifs
      exacts [T.restRepFamily_rigid k _ _, hExt_Ua _, hExt_aU _, hXX])
    Q' hMQ'
  have hcard := T.card_restRepIdx_add_restQ_add_one k; omega

/-! ### 4. Bongartz Complement `bongartzComp` -/

/-- Witness structure for the Bongartz complement of `(T, k)` in $\mathcal{C}_{Q_k}$: a vertex
`v ∉ Q_k`, a right universal extension `0 → relProjRep Q_k v → E → U_k^{\oplus r} → 0`,
and an indecomposable direct summand `comp` of `E` outside `add(U_k)` satisfying
`Ext1(comp, W) = 0` for all `W ∈ C_{Q_k}` with `Ext1(U_k, W) = 0`. -/
structure BongartzExt (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) where
  /-- Vertex outside `Q_k` whose relative projective initiates the universal extension. -/
  v : Fin n
  /-- Proof that `v` does not lie in `T.restQ k`. -/
  hv : v ∉ T.restQ k
  /-- Multiplicity of `U_k` in the quotient of the universal extension. -/
  r : ℕ
  /-- Middle term of the universal extension. -/
  E : SpeciesRep hB₀
  /-- Complementary direct summand to `comp` inside `E`. -/
  K : SpeciesRep hB₀
  /-- Indecomposable Bongartz complement summand of `E`. -/
  comp : SpeciesRep hB₀
  /-- Monomorphism from the relative projective at `v` into `E`. -/
  α : RepHom (relProjRep hB₀ hacyc (T.restQ k) v) E
  /-- Epimorphism from `E` onto `U_k^{\oplus r}`. -/
  β : RepHom E (powRep (T.restRep k) r)
  /-- Exactness of the right universal extension `0 → relProjRep Q_k v → E → U_k^{\oplus r} → 0`. -/
  hse : ShortExact α β
  /-- Direct-sum splitting `comp ⊕ K ≅ E`. -/
  hsplit : Nonempty (RepIso (prodRep comp K) E)
  /-- Indecomposability of the complement summand `comp`. -/
  hindec : IsIndec comp
  /-- `comp` does not belong to `add(U_k)`. -/
  hnotAdd : ¬ InAdd (T.restRep k) comp
  /-- `comp` lies in the vanishing subcategory `InSubcat (T.restQ k)`. -/
  hinSub : InSubcat (T.restQ k) comp
  /-- Vanishing of `Ext1(U_k, comp)`. -/
  hextLeft : Subsingleton (RepExt1 (T.restRep k) comp)
  /-- Bongartz property: `Ext1(comp, W) = 0` for all `W ∈ C_{Q_k}` with `Ext1(U_k, W) = 0`. -/
  hextRight : ∀ W : SpeciesRep hB₀, InSubcat (T.restQ k) W →
    Subsingleton (RepExt1 (T.restRep k) W) → Subsingleton (RepExt1 comp W)

/-- Existence of a Bongartz extension witness for `(T, k)`. -/
theorem exists_bongartzExt (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) :
    Nonempty (BongartzExt hB₀ hacyc T k) := by
  classical
  let Q := T.restQ k
  let U := T.restRep k
  have hStep : ∀ v : {v : Fin n // v ∉ Q},
      ∃ (r : ℕ) (E : SpeciesRep hB₀)
        (α : RepHom (relProjRep hB₀ hacyc Q v.1) E)
        (β : RepHom E (powRep U r)),
        ShortExact α β ∧ InSubcat Q E ∧ Subsingleton (RepExt1 U E) ∧
        (∀ W : SpeciesRep hB₀, InSubcat Q W →
          Subsingleton (RepExt1 U W) → Subsingleton (RepExt1 E W)) := fun v ↦ by
    rcases exists_univExt_right U (relProjRep hB₀ hacyc Q v.1)
      with ⟨r, E, α, β, hse, hsurj⟩
    have hEQ : InSubcat Q E :=
      inSubcat_shortExact_mid hse (inSubcat_relProjRep hB₀ hacyc Q v.1)
        (inSubcat_piRep fun _ ↦ T.restRep_inSubcat k)
    have hUE : Subsingleton (RepExt1 U E) := ⟨fun η₁ η₂ ↦ by
      have hUUr : Subsingleton (RepExt1 U (powRep U r)) :=
        inAdd_ext1_right (T.restRep_rigid k) (inAdd_powRep (inAdd_self U) r)
      have hmem : η₁ - η₂ ∈ LinearMap.range (RepExt1.postComp (U := U) α) := by
        rw [hse.range_postComp_ext1_eq_ker U]; exact hUUr.elim _ _
      rcases hmem with ⟨θ, hθ⟩; rcases hsurj θ with ⟨g, hg⟩
      have hαθ : RepExt1.postComp α θ = 0 := by
        rw [← hg]
        have hmem2 : hse.connCov U g ∈ LinearMap.ker (RepExt1.postComp (U := U) α) := by
          rw [← hse.range_connCov_eq_ker_postComp U]; exact ⟨g, rfl⟩
        exact LinearMap.mem_ker.mp hmem2
      rw [hαθ] at hθ; exact sub_eq_zero.mp hθ.symm⟩
    have hEW : ∀ W : SpeciesRep hB₀, InSubcat Q W →
        Subsingleton (RepExt1 U W) → Subsingleton (RepExt1 E W) := fun W hWQ hUW ↦
      hse.ext1_middle_subsingleton_left W
        (ext1_relProjRep_subsingleton hB₀ hacyc Q v.1 W hWQ)
        (inAdd_ext1_left hUW (inAdd_powRep (inAdd_self U) r))
    exact ⟨r, E, α, β, hse, hEQ, hUE, hEW⟩
  choose rv Ev αv βv hse_v hEQ_v hUE_v hEW_v using hStep
  have hex_not : ∃ v : {v : Fin n // v ∉ Q}, ¬ InAdd U (Ev v) := by
    by_contra hall; push Not at hall
    let spanU : Submodule ℚ (Fin n → ℚ) :=
      Submodule.span ℚ (Set.range fun a : T.restRepIdx k ↦
        fun i : Fin n ↦ ((T.restRepFamily k a).dimVec i : ℚ))
    have hmem_span : ∀ v : {v : Fin n // v ∉ Q},
        (fun i : Fin n ↦ ((relProjRep hB₀ hacyc Q v.1).dimVec i : ℚ)) ∈ spanU := fun v ↦ by
      rcases inAdd_piRep_dimVec_sum_nat (T.restRepFamily_indec k) (hall v) with ⟨c, hc⟩
      have hdimE : (Ev v).dimVec = (relProjRep hB₀ hacyc Q v.1).dimVec +
          (powRep U (rv v)).dimVec := (hse_v v).dimVec_eq
      have hdimP : (relProjRep hB₀ hacyc Q v.1).dimVec =
          ∑ a : T.restRepIdx k,
            ((c a : ℤ) - (rv v : ℤ)) • (T.restRepFamily k a).dimVec := by
        funext i
        have h1 := congr_fun hdimE i; have h2 := congr_fun hc i
        have h3 : (powRep U (rv v)).dimVec i =
            (rv v : ℤ) * ∑ a : T.restRepIdx k, (T.restRepFamily k a).dimVec i := by
          rw [dimVec_piRep]
          simp only [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          dsimp only [U]; rw [dimVec_piRep]; simp only [Finset.sum_apply]
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        rw [h3, Finset.mul_sum] at h1
        have hsub : ∑ a : T.restRepIdx k,
              ((c a : ℤ) - (rv v : ℤ)) * (T.restRepFamily k a).dimVec i =
            (∑ a : T.restRepIdx k, (c a : ℤ) * (T.restRepFamily k a).dimVec i) -
              ∑ a : T.restRepIdx k, (rv v : ℤ) * (T.restRepFamily k a).dimVec i := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      have hvec : (fun i : Fin n ↦ ((relProjRep hB₀ hacyc Q v.1).dimVec i : ℚ)) =
          ∑ a : T.restRepIdx k, (((c a : ℤ) - (rv v : ℤ) : ℤ) : ℚ) •
            (fun i : Fin n ↦ ((T.restRepFamily k a).dimVec i : ℚ)) := by
        funext i; rw [hdimP]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
      rw [hvec]
      exact Submodule.sum_mem spanU fun a _ ↦
        Submodule.smul_mem spanU _ (Submodule.subset_span ⟨a, rfl⟩)
    let s : ℕ := Fintype.card {v : Fin n // v ∉ Q}
    let eqvP : Fin s ≃ {v : Fin n // v ∉ Q} := (Fintype.equivFin _).symm
    let P_fam : Fin s → SpeciesRep hB₀ := fun t ↦ relProjRep hB₀ hacyc Q (eqvP t).1
    have hli : LinearIndependent ℚ (fun t : Fin s ↦
        (⟨fun i : Fin n ↦ ((P_fam t).dimVec i : ℚ), hmem_span (eqvP t)⟩ : spanU)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hlin0 : ∑ t : Fin s, g t • (fun i : Fin n ↦ ((P_fam t).dimVec i : ℚ)) = 0 := by
        simpa using congr_arg Subtype.val hg
      let D : ℕ := ∏ t : Fin s, (g t).den
      have hDpos : (0 : ℚ) < (D : ℚ) := by
        have : 0 < D := Finset.prod_pos fun t _ ↦ (g t).pos
        exact_mod_cast this
      let cZ : Fin s → ℤ := fun t ↦ (g t).num * ↑(∏ u ∈ Finset.univ.erase t, (g u).den)
      have hcZ : ∀ t, (cZ t : ℚ) = (D : ℚ) * g t := fun t ↦ by
        have hprod : D = (g t).den * ∏ u ∈ Finset.univ.erase t, (g u).den :=
          (Finset.mul_prod_erase Finset.univ (fun u ↦ (g u).den) (Finset.mem_univ t)).symm
        rw [hprod]; dsimp only [cZ]; push_cast
        calc ((g t).num : ℚ) * ∏ u ∈ Finset.univ.erase t, ((g u).den : ℚ)
            = (((g t).den : ℚ) * g t) * ∏ u ∈ Finset.univ.erase t, ((g u).den : ℚ) := by
              rw [mul_comm ((g t).den : ℚ), Rat.mul_den_eq_num]
          _ = (((g t).den : ℚ) * ∏ u ∈ Finset.univ.erase t, ((g u).den : ℚ)) * g t := by ring
      have hsumZ : (∑ t : Fin s, cZ t • (P_fam t).dimVec) + (0 : Fin n → ℤ) = 0 := by
        funext i
        have hi := congr_fun hlin0 i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        have hmul : (D : ℚ) * (∑ t : Fin s, g t * ((P_fam t).dimVec i : ℚ)) = 0 := by
          rw [hi, mul_zero]
        rw [Finset.mul_sum] at hmul
        have hcast : ((∑ t : Fin s, cZ t * (P_fam t).dimVec i : ℤ) : ℚ) = 0 := by
          push_cast
          exact (Finset.sum_congr rfl fun t _ ↦ by rw [hcZ t, mul_assoc]).trans hmul
        simpa [Finset.sum_apply] using Int.cast_eq_zero (α := ℚ).mp hcast
      have hc0 := (rigid_dimVec_linearIndep P_fam
        (fun t ↦ isIndec_relProjRep hB₀ hacyc Q (eqvP t).2)
        (fun a b hab ↦ relProjRep_pair_nonIso hB₀ hacyc Q (eqvP a).2 (eqvP b).2
          (fun heq ↦ hab (eqvP.injective (Subtype.ext heq))))
        (fun a b ↦ ext1_relProjRep_subsingleton hB₀ hacyc Q (eqvP a).1 _
          (inSubcat_relProjRep hB₀ hacyc Q (eqvP b).1))
        ∅ (fun _ _ h ↦ (Finset.notMem_empty _ h).elim) cZ 0 (fun _ _ ↦ rfl) hsumZ).1
      intro t
      have hmul0 : (D : ℚ) * g t = 0 := by
        rw [← hcZ t, congr_fun hc0 t, Pi.zero_apply, Int.cast_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hDpos)
    have hcard_le : s ≤ Module.finrank ℚ spanU := by
      simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
    have hfin_le : Module.finrank ℚ spanU ≤ (T.restRepIdx k).card := by
      have h := finrank_span_le_card (R := ℚ) (Set.range fun a : T.restRepIdx k ↦
        fun i : Fin n ↦ ((T.restRepFamily k a).dimVec i : ℚ))
      have hcard_range : (Set.range fun a : T.restRepIdx k ↦
          fun i : Fin n ↦ ((T.restRepFamily k a).dimVec i : ℚ)).toFinset.card ≤
          (T.restRepIdx k).card := by
        have hsub : (Set.range fun a : T.restRepIdx k ↦
            fun i : Fin n ↦ ((T.restRepFamily k a).dimVec i : ℚ)).toFinset =
            Finset.univ.image (fun a : T.restRepIdx k ↦
              fun i : Fin n ↦ ((T.restRepFamily k a).dimVec i : ℚ)) := by ext x; simp
        rw [hsub]; exact (Finset.card_image_le).trans (by simp)
      simpa only [Nat.card_eq_fintype_card, Set.toFinset_card] using h.trans hcard_range
    have hs_eq : s + (T.restQ k).card = n := by
      have h1 : Fintype.card {v : Fin n // v ∉ Q} =
          (Finset.univ.filter (fun v : Fin n ↦ v ∉ Q)).card := Fintype.card_subtype _
      have h2 : Finset.univ.filter (fun v : Fin n ↦ v ∉ Q) = Finset.univ \ Q := by ext v; simp
      rw [h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h1
      have hQle : Q.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ Q
      dsimp only [s, Q] at h1 hQle ⊢; omega
    have hcard_T := T.card_restRepIdx_add_restQ_add_one k; omega
  rcases hex_not with ⟨v, hv_not⟩
  rcases exists_indec_decomp (Ev v) with ⟨m, F, hF, ⟨eF⟩⟩
  have hex_t : ∃ t : Fin m, ¬ InAdd U (F t) := by
    by_contra hall; push Not at hall
    exact hv_not (inAdd_of_iso eF.symm (inAdd_piRep hall))
  rcases hex_t with ⟨t₀, ht₀⟩
  cases m with
  | zero => exact Fin.elim0 t₀
  | succ m' =>
    let K := piRep fun u : Fin m' ↦ F (t₀.succAbove u)
    let eSplit : RepIso (prodRep (F t₀) K) (Ev v) :=
      (RepIso.piSplitAt F t₀).symm.trans eF.symm
    have hSub : InAdd (Ev v) (F t₀) :=
      inAdd_directSummand ((RepIso.prodComm K (F t₀)).trans eSplit) (inAdd_self (Ev v))
    exact ⟨{
      v := v.1, hv := v.2, r := rv v, E := Ev v, K := K, comp := F t₀,
      α := αv v, β := βv v, hse := hse_v v, hsplit := ⟨eSplit⟩,
      hindec := hF t₀, hnotAdd := ht₀, hinSub := inAdd_inSubcat (hEQ_v v) hSub,
      hextLeft := inAdd_ext1_right (hUE_v v) hSub,
      hextRight := fun W hWQ hUW ↦ inAdd_ext1_left (hEW_v v W hWQ hUW) hSub
    }⟩

/-- Chosen Bongartz extension witness for `(T, k)`. -/
def bongartzWitness (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) : BongartzExt hB₀ hacyc T k :=
  Classical.choice (exists_bongartzExt hB₀ hacyc T k)

/-- The Bongartz complement $X_B(T, k)$ of `(U_k, Q_k)` in $\mathcal{C}_{Q_k}$. -/
def bongartzComp (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) : SpeciesRep hB₀ :=
  (bongartzWitness hB₀ hacyc T k).comp

/-- The Bongartz complement `bongartzComp T k` is indecomposable. -/
theorem bongartzComp_indec (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) : IsIndec (bongartzComp hB₀ hacyc T k) :=
  (bongartzWitness hB₀ hacyc T k).hindec

/-- The Bongartz complement `bongartzComp T k` does not lie in `add(U_k)`. -/
theorem bongartzComp_not_inAdd (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) :
    ¬ InAdd (T.restRep k) (bongartzComp hB₀ hacyc T k) :=
  (bongartzWitness hB₀ hacyc T k).hnotAdd

/-- The Bongartz complement `bongartzComp T k` lies in `InSubcat (T.restQ k)`. -/
theorem bongartzComp_inSubcat (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) :
    InSubcat (T.restQ k) (bongartzComp hB₀ hacyc T k) :=
  (bongartzWitness hB₀ hacyc T k).hinSub

/-- `Ext1(U_k, bongartzComp T k) = 0`. -/
theorem restRep_ext1_bongartzComp (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (k : Fin n) :
    Subsingleton (RepExt1 (T.restRep k) (bongartzComp hB₀ hacyc T k)) :=
  (bongartzWitness hB₀ hacyc T k).hextLeft

/-- `Ext1(bongartzComp T k, W) = 0` for every `W ∈ C_{Q_k}` with `Ext1(U_k, W) = 0`. -/
theorem bongartzComp_ext1_of_inSubcat (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (k : Fin n)
    {W : SpeciesRep hB₀} (hWQ : InSubcat (T.restQ k) W)
    (hUW : Subsingleton (RepExt1 (T.restRep k) W)) :
    Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T k) W) :=
  (bongartzWitness hB₀ hacyc T k).hextRight W hWQ hUW

/-- `Ext1(bongartzComp T k, U_k) = 0`. -/
theorem bongartzComp_ext1_restRep (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (k : Fin n) :
    Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T k) (T.restRep k)) :=
  bongartzComp_ext1_of_inSubcat hB₀ hacyc T k (T.restRep_inSubcat k) (T.restRep_rigid k)

/-- The Bongartz complement `bongartzComp T k` is self-rigid. -/
theorem bongartzComp_ext1_self (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (k : Fin n) :
    Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T k) (bongartzComp hB₀ hacyc T k)) :=
  bongartzComp_ext1_of_inSubcat hB₀ hacyc T k
    (bongartzComp_inSubcat hB₀ hacyc T k) (restRep_ext1_bongartzComp hB₀ hacyc T k)

/-- Uniqueness of the Bongartz complement: any indecomposable complement `Y ∈ C_{Q_k}` of `U_k`
with `Ext1(Y, X_B) = 0` is isomorphic to `X_B`. -/
theorem iso_bongartzComp_of_ext1_zero (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (k : Fin n) {Y : SpeciesRep hB₀}
    (hY : IsIndec Y) (hYQ : InSubcat (T.restQ k) Y) (hYnot : ¬ InAdd (T.restRep k) Y)
    (hUY : Subsingleton (RepExt1 (T.restRep k) Y))
    (hYU : Subsingleton (RepExt1 Y (T.restRep k)))
    (hYY : Subsingleton (RepExt1 Y Y))
    (hYX : Subsingleton (RepExt1 Y (bongartzComp hB₀ hacyc T k))) :
    Nonempty (RepIso Y (bongartzComp hB₀ hacyc T k)) :=
  T.rigid_complement_iso_of_mutual k hY (bongartzComp_indec hB₀ hacyc T k)
    hYQ (bongartzComp_inSubcat hB₀ hacyc T k) hYnot (bongartzComp_not_inAdd hB₀ hacyc T k)
    hUY hYU (restRep_ext1_bongartzComp hB₀ hacyc T k) (bongartzComp_ext1_restRep hB₀ hacyc T k)
    hYY (bongartzComp_ext1_self hB₀ hacyc T k)
    hYX (bongartzComp_ext1_of_inSubcat hB₀ hacyc T k hYQ hUY)

/-- Direction `k` in support tilting tuple `T` is *green* iff `T.item k = Sum.inl X` with
`X ≅ bongartzComp T k`. -/
def isGreen (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) : Prop :=
  match T.item k with
  | Sum.inl X => Nonempty (RepIso X (bongartzComp hB₀ hacyc T k))
  | Sum.inr _ => False

/-- Definitional unfolding of `SupportTilt.isGreen`. -/
theorem isGreen_iff (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) :
    T.isGreen hB₀ hacyc k ↔
      match T.item k with
      | Sum.inl X => Nonempty (RepIso X (bongartzComp hB₀ hacyc T k))
      | Sum.inr _ => False := Iff.rfl

/-- At a representation entry `Sum.inl X`, direction `k` is green iff `X ≅ bongartzComp T k`. -/
@[simp]
theorem isGreen_of_item_inl_iff {hacyc : IsAcyclicDiagram B₀} {T : SupportTilt hB₀} {k : Fin n}
    {X : SpeciesRep hB₀} (h : T.item k = Sum.inl X) :
    T.isGreen hB₀ hacyc k ↔ Nonempty (RepIso X (bongartzComp hB₀ hacyc T k)) := by
  rw [isGreen, h]

/-- A shifted projective entry `Sum.inr v` is never green. -/
@[simp]
theorem not_isGreen_of_item_inr {hacyc : IsAcyclicDiagram B₀} {T : SupportTilt hB₀} {k v : Fin n}
    (h : T.item k = Sum.inr v) : ¬ T.isGreen hB₀ hacyc k := by
  rw [isGreen, h]; exact id

/-- A representation entry `Sum.inl X` with `Ext1(X, bongartzComp T k) = 0` is green. -/
theorem isGreen_of_item_inl_ext1_bongartz (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (T : SupportTilt hB₀) (k : Fin n) {X : SpeciesRep hB₀}
    (hX : T.item k = Sum.inl X)
    (hext : Subsingleton (RepExt1 X (bongartzComp hB₀ hacyc T k))) :
    T.isGreen hB₀ hacyc k := by
  unfold isGreen; rw [hX]
  exact iso_bongartzComp_of_ext1_zero hB₀ hacyc T k
    (T.indec k X hX) (T.item_inl_inSubcat k hX) (T.item_inl_not_inAdd_restRep k hX)
    (T.restRep_ext1_item_inl k hX) (T.item_inl_ext1_restRep k hX)
    (T.rigid k k X X hX hX) hext

/-- Every direction `k` is green in the initial projective tuple `SupportTilt.init`. -/
theorem init_isGreen (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (k : Fin n) :
    (init hB₀ hacyc).isGreen hB₀ hacyc k :=
  isGreen_of_item_inl_ext1_bongartz hB₀ hacyc (init hB₀ hacyc) k rfl
    (ext1_projRep_subsingleton hB₀ hacyc k _)

/-- Two support tilting tuples that agree away from `k` have isomorphic `restRep k`. -/
def restRepIsoOfAgreeNe {T T' : SupportTilt hB₀} {k : Fin n}
    (hagree : ∀ j ≠ k, T'.item j = T.item j) :
    RepIso (T'.restRep k) (T.restRep k) := by
  have hIdxEq : T'.restRepIdx k = T.restRepIdx k := by
    ext j; simp only [restRepIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hjk, hL⟩ ↦ ⟨hjk, (hagree j hjk) ▸ hL⟩,
      fun ⟨hjk, hL⟩ ↦ ⟨hjk, (hagree j hjk).symm ▸ hL⟩⟩
  let eqv : T'.restRepIdx k ≃ T.restRepIdx k :=
    Equiv.subtypeEquivRight (fun j ↦ by rw [hIdxEq])
  have hfam : ∀ a : T'.restRepIdx k,
      T'.restRepFamily k a = T.restRepFamily k (eqv a) := fun a ↦ by
    have h3 : T'.item a.1 = T.item (eqv a).1 := hagree a.1 (Finset.mem_filter.mp a.2).2.1
    rw [T'.item_eq_inl_restRepFamily k a, T.item_eq_inl_restRepFamily k (eqv a)] at h3
    exact Sum.inl.inj h3
  let ofEq : ∀ {V W : SpeciesRep hB₀}, V = W → RepIso V W := fun h ↦ by
    subst h; exact RepIso.refl _
  let eMid : RepIso (T'.restRep k)
      (piRep fun a : T'.restRepIdx k ↦ T.restRepFamily k (eqv a)) :=
    { toHom := piMk fun a ↦ (ofEq (hfam a)).toHom.comp (piProj (T'.restRepFamily k) a)
      invHom := piMk fun a ↦ (ofEq (hfam a)).invHom.comp
        (piProj (fun b : T'.restRepIdx k ↦ T.restRepFamily k (eqv b)) a)
      inv_comp := by
        ext i x; funext a
        change ((ofEq (hfam a)).invHom.comp (ofEq (hfam a)).toHom).apply i (x a) = x a
        rw [(ofEq (hfam a)).inv_comp]; rfl
      comp_inv := by
        ext i y; funext a
        change ((ofEq (hfam a)).toHom.comp (ofEq (hfam a)).invHom).apply i (y a) = y a
        rw [(ofEq (hfam a)).comp_inv]; rfl }
  exact eMid.trans (RepIso.piEquiv (T.restRepFamily k) eqv)

/-- Two support tilting tuples agreeing away from `k` have the same shifted vertex set `restQ k`. -/
theorem restQ_eq_of_agree_ne {T T' : SupportTilt hB₀} {k : Fin n}
    (hagree : ∀ j ≠ k, T'.item j = T.item j) :
    T'.restQ k = T.restQ k := by
  ext v; simp only [mem_restQ_iff]
  exact ⟨fun ⟨j, hjk, hj⟩ ↦ ⟨j, hjk, (hagree j hjk).symm.trans hj⟩,
    fun ⟨j, hjk, hj⟩ ↦ ⟨j, hjk, (hagree j hjk).trans hj⟩⟩

/-- Two support tilting tuples that agree away from `k` have isomorphic Bongartz complements
at `k`. -/
theorem bongartzComp_iso_of_agree_ne (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) {T T' : SupportTilt hB₀} {k : Fin n}
    (hagree : ∀ j ≠ k, T'.item j = T.item j) :
    Nonempty (RepIso (bongartzComp hB₀ hacyc T' k) (bongartzComp hB₀ hacyc T k)) := by
  have hQeq := restQ_eq_of_agree_ne hagree
  let hUiso := restRepIsoOfAgreeNe hagree
  have hXB'_Q : InSubcat (T.restQ k) (bongartzComp hB₀ hacyc T' k) :=
    hQeq ▸ bongartzComp_inSubcat hB₀ hacyc T' k
  have hXB'_not : ¬ InAdd (T.restRep k) (bongartzComp hB₀ hacyc T' k) :=
    fun hin ↦ bongartzComp_not_inAdd hB₀ hacyc T' k (inAdd_of_iso_left hUiso.symm hin)
  have hU_XB' : Subsingleton (RepExt1 (T.restRep k) (bongartzComp hB₀ hacyc T' k)) :=
    (hUiso.ext1EquivLeft _).toEquiv.subsingleton_congr.mpr
      (restRep_ext1_bongartzComp hB₀ hacyc T' k)
  have hXB'_U : Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T' k) (T.restRep k)) :=
    (hUiso.ext1EquivRight _).toEquiv.subsingleton_congr.mp
      (bongartzComp_ext1_restRep hB₀ hacyc T' k)
  have hXB_Q' : InSubcat (T'.restQ k) (bongartzComp hB₀ hacyc T k) :=
    hQeq.symm ▸ bongartzComp_inSubcat hB₀ hacyc T k
  have hU'_XB : Subsingleton (RepExt1 (T'.restRep k) (bongartzComp hB₀ hacyc T k)) :=
    (hUiso.ext1EquivLeft _).toEquiv.subsingleton_congr.mp
      (restRep_ext1_bongartzComp hB₀ hacyc T k)
  have hXB'_XB :
      Subsingleton (RepExt1 (bongartzComp hB₀ hacyc T' k) (bongartzComp hB₀ hacyc T k)) :=
    bongartzComp_ext1_of_inSubcat hB₀ hacyc T' k hXB_Q' hU'_XB
  exact iso_bongartzComp_of_ext1_zero hB₀ hacyc T k
    (bongartzComp_indec hB₀ hacyc T' k) hXB'_Q hXB'_not hU_XB' hXB'_U
    (bongartzComp_ext1_self hB₀ hacyc T' k) hXB'_XB

end SupportTilt

end SupportTilting

end SpeciesRep

end TauCeti
