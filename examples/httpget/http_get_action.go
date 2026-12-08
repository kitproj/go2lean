// Package httpget is a copy of HTTPGetAction from Kit (github.com/kitproj/kit,
// internal/types/http_get_action.go), with //lean: contracts and no change to
// the code. URL and Unstring are not here: they use net/url, which go2lean
// cannot translate.
package httpget

import (
	"fmt"
	"strings"
)

// HTTPGetAction describes an action based on HTTP Locks requests.
type HTTPGetAction struct {
	// Scheme to use for connecting to the host. Defaults to HTTP.
	Scheme string `json:"scheme,omitempty"`
	// Number of the port
	Port uint16 `json:"port,omitempty"`
	// Path to access on the HTTP server.
	Path string `json:"path,omitempty"`
}

// GetProto gives the scheme in lower case, or "http" if there is none.
//
//lean:ensures a.Scheme == "" ==> result == "http"
//lean:ensures a.Scheme != "" ==> result == strings.ToLower(a.Scheme)
//lean:ensures a.Scheme == "HTTPS" ==> result == "https"
func (a HTTPGetAction) GetProto() string {
	if a.Scheme == "" {
		return "http"
	}
	return strings.ToLower(a.Scheme)
}

// GetURL gives the URL to get. The model does not know the text of
// fmt.Sprintf, so the contract is only that it does not panic.
//
//lean:ensures len(result) >= 0
func (a HTTPGetAction) GetURL() string {
	return fmt.Sprintf("%s://localhost:%v%s", a.GetProto(), a.GetPort(), a.Path)
}

// GetPort gives the port, or the default port of the scheme.
//
//lean:ensures result > 0
//lean:ensures a.Port > 0 ==> result == a.Port
//lean:ensures a.Port == 0 && strings.ToLower(a.Scheme) == "https" ==> result == 443
//lean:ensures a.Port == 0 && strings.ToLower(a.Scheme) != "https" ==> result == 80
func (a HTTPGetAction) GetPort() uint16 {
	if a.Port > 0 {
		return a.Port
	}
	if a.GetProto() == "https" {
		return 443
	}
	return 80
}
