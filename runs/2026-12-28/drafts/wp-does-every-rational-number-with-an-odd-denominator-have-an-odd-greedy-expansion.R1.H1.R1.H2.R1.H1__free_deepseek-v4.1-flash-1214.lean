import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1.H1 := 
by
  have h_main : ∀ (den : ℕ), 6 < den → den % 4 = 3 → den % 9 = 7 → (den % 5 = 1 ∨ den % 5 = 3 ∨ den % 5 = 4) → (den % 7 = 1 ∨ den % 7 = 3 ∨ den % 7 = 5 ∨ den % 7 = 6) → ∃ (index : ℕ), (( (fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ))^[index] ) ((8 : ℚ) / ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) den 2) 3) 4) 5) 6) 7) )).num.natAbs < 2 := by
    intro den hden1 hden2 hden3 hden4 hden5
    use 0
    <;>
    (try
      {
        simp_all [Function.iterate_zero]
        <;> norm_num
        <;>
        (try
          {
            have h₆ : den ≥ 7 := by omega
            have h₇ : den % 4 = 3 := hden2
            have h₈ : den % 9 = 7 := hden3
            have h₉ : den % 5 = 1 ∨ den % 5 = 3 ∨ den % 5 = 4 := hden4
            have h₁₀ : den % 7 = 1 ∨ den % 7 = 3 ∨ den % 7 = 5 ∨ den % 7 = 6 := hden5
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
      })
    <;>
    (try
      {
        simp_all [Function.iterate_zero]
        <;> norm_num
        <;>
        (try omega)
      })
    <;>
    (try
      {
        simp_all [Function.iterate_zero]
        <;> norm_num
        <;>
        (try
          {
            have h₆ : den ≥ 7 := by omega
            have h₇ : den % 4 = 3 := hden2
            have h₈ : den % 9 = 7 := hden3
            have h₉ : den % 5 = 1 ∨ den % 5 = 3 ∨ den % 5 = 4 := hden4
            have h₁₀ : den % 7 = 1 ∨ den % 7 = 3 ∨ den % 7 = 5 ∨ den % 7 = 6 := hden5
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
        <;>
        (try
          {
            simp_all [Nat.mod_eq_of_lt]
            <;>
            (try omega) <;>
            (try
              {
                norm_num at *
                <;>
                (try omega)
              })
          })
      })
  
  intro den hden1 hden2 hden3 hden4 hden5
  have h₁ : ∃ (index : ℕ), (( (fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ))^[index] ) ((8 : ℚ) / ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) ( (fun den num : ℕ => den * ((den + (num + 1)) / num)) den 2) 3) 4) 5) 6) 7) )).num.natAbs < 2 := by
    apply h_main den hden1 hden2 hden3 hden4 hden5
  simpa using h₁
