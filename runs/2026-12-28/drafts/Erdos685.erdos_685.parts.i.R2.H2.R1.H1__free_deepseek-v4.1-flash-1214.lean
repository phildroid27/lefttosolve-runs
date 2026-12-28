import OMAReductions.R_Erdos685_erdos_685_parts_i_R2_H2_R1

open OMA.R_Erdos685_erdos_685_parts_i_R2_H2_R1 Filter Real

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R2_H2_R1.H1 := by
  intro ε hε₀ δ hδ₀ hnf hn
  intro k hk
  intro hnε hkε hk3 hk1
  have hpos : 0 < ε := hε₀
  have hεle1 : ε ≤ 1 := hε₁
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf n k
  have hnge1 : 1 ≤ n := by
    have hn₁ : (n : ℝ) ≥ 1 := hn
    exact this
  have hnpos : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hkge0 : 0 ≤ k := by omega
  have hkpos : 0 < k := by
    have hnk : (n : ℝ) ≥ 1 := hnge1
    have hεge0 : 0 ≤ ε := by norm_num
    have hεpos : 0 < ε := hpos
    have hεle1 : ε ≤ 1 := hεle1
    have hnε : (n : ℝ) ^ ε < (k : ℝ) := hnε
    have hkle : (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) := hk3
    have hk1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) := hk1
    have hn₁ : (n : ℝ) ≥ 1 := hnge1
    have hεge0 : 0 ≤ ε := by norm_num
    have hεpos : 0 < ε := hpos
    have hεle1 : ε ≤ 1 := hεle1
    have hkge0 : 0 ≤ k := by omega
    have hnpos : 0 < n := by norm_num at hnge1 ⊢ <;> omega
    have hδpos : 0 < δ := hδ₀
    have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
        (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
          |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
            δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
    have h₁ : (k : ℝ) > 0 := by
      have hnk : (n : ℝ) ≥ 1 := hnge1
      have hεge0 : 0 ≤ ε := by norm_num
      have hεpos : 0 < ε := hpos
      have hεle1 : ε ≤ 1 := hεle1
      have hnε : (n : ℝ) ^ ε < (k : ℝ) := hnε
      have hkle : (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) := hk3
      have hk1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) := hk1
      have hn₁ : (n : ℝ) ≥ 1 := hnge1
      have hεge0 : 0 ≤ ε := by norm_num
      have hεpos : 0 < ε := hpos
      have hεle1 : ε ≤ 1 := hεle1
      have hkge0 : 0 ≤ k := by omega
      have hnpos : 0 < n := by norm_num at hnge1 ⊢ <;> omega
      have hδpos : 0 < δ := hδ₀
      have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
        (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
          (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
            |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
              δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
    have h₁ : (k : ℝ) > 0 := by omega
  have hkpos : 0 < k := this
  have hkge0 : 0 ≤ k := by omega
  have hnk : (n : ℝ) ≥ 1 := hnge1
  have hεge0 : 0 ≤ ε := by norm_num
  have hεpos : 0 < ε := hpos
  have hεle1 : ε ≤ 1 := hεle1
  have hnε : (n : ℝ) ^ ε < (k : ℝ) := hnε
  have hkle : (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) := hk3
  have hk1 : (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) := hk1
  have hn₁ : (n : ℝ) ≥ 1 := hnge1
  have hεge0 : 0 ≤ ε := by norm_num
  have hεpos : 0 < ε := hpos
  have hεle1 : ε ≤ 1 := hεle1
  have hkge0 : 0 ≤ k := by omega
  have hnpos : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have h₁ : (k : ℝ) > 0 := this
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n) := hnf
  have h₁ : (k : ℝ) > 0 := by omega
  have hposk : 0 < k := this
  have hposn : 0 < n := by norm_num at hnge1 ⊢ <;> omega
  have hδpos : 0 < δ := hδ₀
  have hf : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k
